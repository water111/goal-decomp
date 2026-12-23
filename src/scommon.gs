(define *foo* 12)

(define list (lambda (&rest xs) xs))
(define first (lambda (x) (car x)))
(define cadr (lambda (x) (car (cdr x))))
(define cddr (lambda (x) (cdr (cdr x))))
(define caddr (lambda (x) (car (cddr x))))
(define second cadr)

(define list-tail
  (lambda (xs k)
    (if (= k 0) xs (list-tail (cdr xs) (- k 1)))))

(define list-ref
  (lambda (xs k)
    (car (list-tail xs k))))

(define assq
  (lambda (key alist)
    (cond
      ((null? alist) #f)
      ((eq? key (car (car alist))) (car alist))
      (else (assq key (cdr alist))))))

(define map
  (lambda (f xs)
    (cond
      ((null? xs) '())
      (else (cons (f (car xs)) (map f (cdr xs)))))))

(define not (lambda (x) (cond (x #f) (else #t))))

(define filter
  (lambda (f xs)
    (cond
      ((null? xs) '())
      ((f (car xs)) (cons (car xs) (filter f (cdr xs))))
      (else (filter f (cdr xs))))))

(define length
  (lambda (xs)
    (let ((n 0))
      (while (type? 'pair xs)
        (set! n (+ n 1))
        (set! xs (cdr xs)))
      n)))

(define if
  (macro (test yes no)
    `(cond (,test ,yes) (else ,no))))

(define with-gensyms
  (macro (names &rest body)
    `(let ,(map (lambda (name) `(,name (gensym))) names)
       ,@body)))

(define +!
  (macro (var amount)
    `(set! ,var (+ ,var ,amount))))

(define dotimes
  (macro (binding &rest body)
    (let ((i (car binding)))
      (with-gensyms (end)
        `(let ((,end ,(cadr binding))
               (,i 0))
           (while (< ,i ,end)
             ,@body
             (+! ,i 1))
           ,(if (null? (cddr binding)) #f (caddr binding)))))))

(define append
  (lambda (xs ys)
    (if (null? xs) ys (cons (car xs) (append (cdr xs) ys)))))

;; Return the body and the optional arguments to define.
;; A string on its own is the function's return value.
(define get-docstring
  (lambda (body)
    (if (and (type? 'pair body) (type? 'string (car body)) (type? 'pair (cdr body)))
        (list (cdr body) `(:documentation ,(car body)))
        (list body '()))))

(define string-map
  (lambda (f str)
    (list->string (map f (string->list str)))))

(define append-map
  (lambda (f xs)
    (if (null? xs) '() (append (f (car xs)) (append-map f (cdr xs))))))
