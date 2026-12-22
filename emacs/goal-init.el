;;; goal-init.el --- Personal Emacs setup for GOAL  -*- lexical-binding: t; -*-

(setq inhibit-startup-screen t
      custom-file (expand-file-name "custom.el" user-emacs-directory))
(load custom-file t t)
(let ((backup-dir (expand-file-name "backups/" user-emacs-directory)))
  (make-directory backup-dir t)
  (setq backup-directory-alist `(("." . ,backup-dir))))

(add-to-list 'load-path (file-name-directory load-file-name))

(add-to-list 'custom-theme-load-path (file-name-directory load-file-name))
(load-theme 'goal-x11 t)

(defun goal-set-frame-font (frame)
  "Use a scalable Courier-style font on graphical displays."
  (when (display-graphic-p frame)
    (with-selected-frame frame
      (when (find-font (font-spec :family "Liberation Mono"))
        (set-frame-font "Liberation Mono-12" t)))))

(add-hook 'after-make-frame-functions #'goal-set-frame-font)
(mapc #'goal-set-frame-font (frame-list))

(setq show-paren-delay 0
      blink-matching-paren nil)
(show-paren-mode 1)

(require 'evil)
(evil-mode 1)

(defun goal-insert-j ()
  "Leave Insert mode on a quick jk.  Otherwise insert j normally."
  (interactive)
  (let ((next (read-event nil nil 0.20)))
    (if (eq next ?k)
        (evil-normal-state)
      (let ((last-command-event ?j))
        (self-insert-command 1))
      (when next
        (push (cons t next) unread-command-events)))))

(define-key evil-insert-state-map "j" #'goal-insert-j)

(require 'goal)
(global-set-key (kbd "<f5>") #'goal-repl)
(global-set-key (kbd "S-<f5>") #'goal-recompile-file)
(global-set-key (kbd "<f6>") #'goal-restart-repl)
(global-set-key (kbd "<f7>") #'goal-indent-file)
(global-set-key (kbd "<f8>") #'goal-last-error)
(global-set-key (kbd "<f9>") #'goal-disassemble)
(global-set-key (kbd "S-<f9>") #'goal-disassemble-reference)
(global-set-key (kbd "<f10>") #'goal-diff)
(global-set-key (kbd "S-<f10>") #'goal-ediff)
