(define *foo* 12)

(define list (lambda (&rest xs) xs))
(define first (lambda (x) (car x)))
(define cadr (lambda (x) (car (cdr x))))
(define cddr (lambda (x) (cdr (cdr x))))
(define caddr (lambda (x) (car (cddr x))))
(define second cadr)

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
