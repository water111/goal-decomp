;;; goal.el --- GOAL source editing and compiler REPL  -*- lexical-binding: t; -*-

(require 'comint)
(require 'compile)
(require 'diff-mode)
(require 'ediff)
(require 'evil)
(require 'icomplete)

(defconst goal-root (expand-file-name ".." (file-name-directory load-file-name)))
(defvar goal-project nil "Project file selected for the current compiler session.")
(defconst goal-repl-buffer "*goalc*")
(defconst goal-error-regexp
  (rx line-start (* blank) "-->" (+ blank)
      (group (+ nonl) ".g" (any "cp")) ":"
      (group (+ digit)) ":" (group (+ digit))))

(defun goal-indent-file ()
  "Indent the entire file with its major mode's indentation rules."
  (interactive)
  (unless buffer-file-name
    (user-error "Switch to a file buffer to indent it"))
  (save-excursion
    (save-restriction
      (widen)
      (atomic-change-group
        (indent-region (point-min) (point-max))))))

(defun goal-indent-function (indent-point state)
  "Indent GOAL definitions, project forms, method lists and loop bodies by two spaces."
  (or (save-excursion
        (goto-char (nth 1 state))
        (let ((column (current-column)))
          (cond
           ((looking-at-p (rx "(" (or "package" "library"
                                      "rlet" "loop" "until" "unroll" "defun-recursive" "deftype" "defenum"
                                      ":methods" ":private-methods" ":states" ":state-methods")
                              symbol-end))
            (+ column 2))
           ;; Enum members are data, even when the first one is a symbol.
           ((and (> (car state) 1)
                 (progn (backward-up-list) (looking-at-p (rx "(defenum" symbol-end))))
            (1+ column)))))
      (common-lisp-indent-function indent-point state)))

(define-derived-mode goal-mode lisp-mode "GOAL"
  "Edit GOAL source and project files."
  (setq-local indent-tabs-mode nil
              lisp-indent-function #'goal-indent-function)
  (font-lock-add-keywords
   nil `((,(rx "(" (group (or "deftype-extern" "defenum" "deftype" "package" "library"))
               (+ space) (group (+ (or word (syntax symbol)))))
          (1 font-lock-keyword-face) (2 font-lock-type-face)))))

(add-to-list 'auto-mode-alist '("\\.g[cp]\\'" . goal-mode))

(defvar goal-reference-projects nil
  "Overrides mapping .gp files to reference directories, relative to `goal-root'.")

(defvar-local goal-disassembly-object nil)
(defvar-local goal-disassembly-view nil)

(define-derived-mode goal-disassembly-mode special-mode "GOAL Disassembly"
  "View the output of this checkout's objdump."
  (setq-local truncate-lines t))

(define-derived-mode goal-diff-mode diff-mode "GOAL Diff"
  "Compare reference and compiled GOAL disassembly."
  (evil-local-set-key 'normal (kbd "] c") #'diff-hunk-next)
  (evil-local-set-key 'normal (kbd "[ c") #'diff-hunk-prev))

(evil-set-initial-state 'goal-disassembly-mode 'normal)
(evil-set-initial-state 'goal-diff-mode 'normal)

(defun goal-project-directory (dir)
  "Find the nearest directory containing a GOAL project above DIR."
  (locate-dominating-file dir (lambda (d) (directory-files d nil "\\.gp\\'" t 1))))

(defun goal-find-file ()
  "Fuzzy-find a source or project file in the current GOAL project."
  (interactive)
  (let* ((root (or (goal-project-directory
                    (if goal-disassembly-object
                        (file-name-directory goal-disassembly-object)
                      default-directory))
                   (and goal-project (file-name-directory goal-project))
                   (user-error "Open a GOAL source file or select a project with F6")))
         (files (mapcar (lambda (f) (file-relative-name f root))
                        (directory-files-recursively root "\\.g[cp]\\'")))
         (icomplete-mode t)
         (icomplete-vertical-mode t)
         (icomplete-scroll t)
         (icomplete-show-matches-on-no-input t)
         (icomplete-hide-common-prefix nil)
         (icomplete-prospects-height 12)
         (completion-styles '(flex))
         (completion-ignore-case t)
         (file (minibuffer-with-setup-hook
                   (lambda ()
                     (icomplete-minibuffer-setup)
                     (use-local-map
                      (make-composed-keymap
                       (list (define-keymap "RET" #'icomplete-force-complete-and-exit)
                             icomplete-vertical-mode-minibuffer-map)
                       (current-local-map))))
                 (completing-read "GOAL file: " files nil t))))
    (when (string-empty-p file) (user-error "No file selected"))
    (when (window-parameter nil 'window-side)
      (select-window (get-mru-window)))
    (find-file (expand-file-name file root))))

(defun goal-source-root ()
  "Return the project directory for the current GOAL source file."
  (unless (and buffer-file-name (string-suffix-p ".gc" buffer-file-name))
    (user-error "Open a GOAL source file first"))
  (or (goal-project-directory (file-name-directory buffer-file-name))
      (user-error "No GOAL project found above %s" buffer-file-name)))

(defun goal-object-file ()
  "Find the compiled object for the current GOAL source file."
  (let ((root (goal-source-root)))
    (expand-file-name (concat "obj/" (file-name-base buffer-file-name) ".o") root)))

(defun goal-reference-object (object)
  "Find the reference for OBJECT using the selected project or its sibling .gp."
  (let* ((root (file-name-directory (directory-file-name (file-name-directory object))))
         (projects (directory-files root t "\\.gp\\'"))
         (project (or (car (member goal-project projects))
                      (and (= (length projects) 1) (car projects))
                      (user-error "Select a project in %s with F6 first" root)))
         (name (file-relative-name project goal-root))
         (dir (or (cdr (assoc name goal-reference-projects))
                  (with-temp-buffer
                    (insert-file-contents project)
                    (when (looking-at ";; +\\(goal-reference/[^, \t\n\r]+\\)")
                      (match-string 1)))
                  (user-error "No reference build configured for %s" name))))
    (expand-file-name (concat dir "/obj/" (file-name-nondirectory object)) goal-root)))

(defun goal-objdump (object)
  "Return the disassembly of OBJECT."
  (let ((program (expand-file-name "target/debug/objdump" goal-root)))
    (unless (file-readable-p object)
      (user-error "Cannot read object %s" object))
    (unless (file-executable-p program)
      (user-error "Run cargo build --bin objdump in %s first" goal-root))
    (with-temp-buffer
      (unless (equal 0 (call-process program nil t nil object))
        (user-error "objdump failed for %s. %s" object (string-trim (buffer-string))))
      (buffer-string))))

(defun goal-unified-diff (reference object)
  "Return a unified diff from REFERENCE to OBJECT."
  (let ((file (make-temp-file "goal-reference-" nil nil (goal-objdump reference))))
    (unwind-protect
        (with-temp-buffer
          (insert (goal-objdump object))
          (let ((status (call-process-region
                         (point-min) (point-max) "diff" t t nil "-u"
                         "-L" (file-relative-name reference goal-root)
                         "-L" (file-relative-name object goal-root) file "-")))
            (cond ((equal status 0) "Disassemblies match.\n")
                  ((equal status 1) (buffer-string))
                  (t (user-error "diff failed. %s" (buffer-string))))))
      (delete-file file))))

(defun goal-show-disassembly (view)
  (let* ((object (or goal-disassembly-object (goal-object-file)))
         (reference (unless (eq view 'current) (goal-reference-object object)))
         (diff (eq view 'diff))
         (output (if diff (goal-unified-diff reference object)
                   (goal-objdump (or reference object))))
         (buffer (get-buffer-create "*GOAL Disassembly*"))
         (line (if (and (eq buffer (current-buffer)) (eq view goal-disassembly-view))
                   (line-number-at-pos) 1)))
    (with-current-buffer buffer
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert output)
        (goto-char (point-min))
        (forward-line (1- line)))
      (if diff (goal-diff-mode) (goal-disassembly-mode))
      (setq-local goal-disassembly-object object
                  goal-disassembly-view view
                  buffer-read-only t
                  header-line-format
                  (concat (when diff "Diff against ")
                          (file-relative-name (or reference object) goal-root)))
      (evil-local-set-key 'normal (kbd "q") #'quit-window)
      (evil-local-set-key 'normal (kbd "g r") #'goal-refresh-disassembly)
      (set-buffer-modified-p nil))
    (select-window
     (display-buffer-in-side-window buffer '((side . right) (window-width . 0.45))))))

(defun goal-refresh-disassembly ()
  (interactive)
  (goal-show-disassembly goal-disassembly-view))

(defun goal-disassemble ()
  "Show the last compiled object."
  (interactive)
  (goal-show-disassembly 'current))

(defun goal-disassemble-reference ()
  "Show the reference object."
  (interactive)
  (goal-show-disassembly 'reference))

(defun goal-diff ()
  "Show the differences from the reference object."
  (interactive)
  (goal-show-disassembly 'diff))

(defun goal-ediff ()
  "Compare reference and compiled disassembly side by side."
  (interactive)
  (let* ((object (or goal-disassembly-object (goal-object-file)))
         (reference (goal-reference-object object))
         (left (goal-objdump reference))
         (right (goal-objdump object))
         (windows (current-window-configuration))
         (ediff-window-setup-function #'ediff-setup-windows-plain)
         (ediff-split-window-function #'split-window-horizontally))
    (if (equal left right)
        (message "Disassemblies match.")
      (let* ((a (generate-new-buffer "*GOAL Reference*"))
             (b (generate-new-buffer "*GOAL Compiled*"))
             (cleanup (lambda ()
                        (set-window-configuration windows)
                        (dolist (buf (list a b))
                          (when (buffer-live-p buf) (kill-buffer buf))))))
        (unwind-protect
            (progn
              (dolist (buf (list a b))
                (with-current-buffer buf
                  (insert (if (eq buf a) left right))
                  (goto-char (point-min))
                  (goal-disassembly-mode)
                  (setq-local header-line-format
                              (file-relative-name (if (eq buf a) reference object) goal-root))
                  (set-buffer-modified-p nil)))
              (select-window (frame-first-window nil))
              (delete-other-windows)
              (ediff-buffers a b
                             (list (lambda ()
                                     (add-hook 'ediff-after-quit-hook-internal cleanup nil t))))
              (setq cleanup nil))
          (when cleanup (funcall cleanup)))))))

(define-derived-mode goal-repl-mode comint-mode "goalc"
  "Interact with the GOAL compiler."
  (setq-local comint-prompt-regexp "^g([0-9]+): "
              comint-use-prompt-regexp t
              comint-prompt-read-only t
              comint-scroll-to-bottom-on-output t)
  (setq-local compilation-error-regexp-alist `((,goal-error-regexp 1 2 3))
              compilation-error-screen-columns nil
              compilation-first-column 1)
  (compilation-shell-minor-mode 1)
  (evil-local-set-key 'insert (kbd "RET") #'comint-send-input)
  (evil-local-set-key 'insert (kbd "<up>") #'comint-previous-input)
  (evil-local-set-key 'insert (kbd "<down>") #'comint-next-input))

(evil-set-initial-state 'goal-repl-mode 'insert)

(dolist (map (list goal-mode-map goal-repl-mode-map goal-disassembly-mode-map goal-diff-mode-map))
  (evil-define-key* '(normal insert) map (kbd "C-p") #'goal-find-file))

(defun goal-default-project ()
  "Prefer the current .gp file, a nearby project.gp, then the Jak 1 type test."
  (let ((dir (locate-dominating-file default-directory "project.gp"))
        (test (expand-file-name "target/jak1-types/project.gp" goal-root)))
    (cond ((and buffer-file-name (string-suffix-p ".gp" buffer-file-name)) buffer-file-name)
          (dir (expand-file-name "project.gp" dir))
          ((file-exists-p test) test))))

(defun goal-read-project ()
  (let* ((file (or (and (derived-mode-p 'goal-repl-mode) goal-project)
                   (goal-default-project) goal-project))
         (dir (if file (file-name-directory file) goal-root)))
    (expand-file-name (read-file-name "GOAL project: " dir file t))))

(defun goal-start-repl (project)
  "Run the compiler on PROJECT using the sources in this checkout."
  (unless (and (file-regular-p project) (string-suffix-p ".gp" project))
    (user-error "Expected a .gp project file, got %s" project))
  (let* ((default-directory (file-name-as-directory goal-root))
         (exec-path (cons (expand-file-name "~/.cargo/bin") exec-path))
         (cargo (or (executable-find "cargo") (user-error "Cannot find cargo")))
         (process-connection-type nil)
         (buffer (get-buffer-create goal-repl-buffer)))
    (when-let ((process (get-buffer-process buffer)))
      (delete-process process))
    (with-current-buffer buffer
      (let ((inhibit-read-only t))
        (erase-buffer))
      (setq default-directory (file-name-as-directory goal-root))
      (make-comint-in-buffer "goalc" buffer cargo nil
                             "run" "--quiet" "--bin" "goalc" "--" project)
      (goal-repl-mode)
      (setq-local compilation-search-path (list (file-name-directory project)))
      (setq-local header-line-format (abbreviate-file-name project)))
    (setq goal-project project)))

(defun goal-show-repl ()
  (select-window
   (display-buffer-in-side-window
    (get-buffer goal-repl-buffer) '((side . bottom) (window-height . 0.33))))
  (goto-char (point-max))
  (evil-insert-state))

(defun goal-last-error ()
  "Visit the most recent GOAL source location in the REPL."
  (interactive)
  (let ((buffer (get-buffer goal-repl-buffer)))
    (unless buffer (user-error "No GOAL session yet"))
    (goal-show-repl)
    (unless (re-search-backward goal-error-regexp nil t)
      (user-error "No source errors in the REPL"))
    (compile-goto-error)))

(defun goal-repl ()
  "Start or focus goalc.  From a live REPL, return to the editor."
  (interactive)
  (if (and (derived-mode-p 'goal-repl-mode) (comint-check-proc (current-buffer)))
      (other-window 1)
    (unless (comint-check-proc goal-repl-buffer)
      (goal-start-repl (or goal-project (goal-default-project) (goal-read-project))))
    (goal-show-repl)))

(defun goal-recompile-file ()
  "Save the current GOAL source and build it in the REPL without leaving the editor."
  (interactive)
  (let* ((root (goal-source-root))
         (projects (directory-files root t "\\.gp\\'"))
         (command (format "(m %S)" (file-name-base buffer-file-name))))
    (if (comint-check-proc goal-repl-buffer)
        (unless (member goal-project projects)
          (user-error "The REPL is running another project. Select this one with F6"))
      (goal-start-repl
       (or (car (member goal-project projects))
           (and (length= projects 1) (car projects))
           (user-error "Select a project with F6 first"))))
    (when (buffer-modified-p) (save-buffer))
    (save-selected-window
      (goal-show-repl)
      (unless (= (process-mark (get-buffer-process (current-buffer))) (point-max))
        (user-error "Finish or clear the pending REPL input first"))
      (insert command)
      (comint-send-input))))

(defun goal-restart-repl (project)
  "Select a project and restart goalc, clearing the previous session."
  (interactive (list (goal-read-project)))
  (goal-start-repl project)
  (goal-show-repl))

(provide 'goal)
