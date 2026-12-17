;; goal-reference/jak1/20010901
;; September Preview 20010901

(package kernel
  "gcommon"
  ("gstring-h" "gcommon")
  ("gkernel-h" "gcommon")
  ("gkernel" "gkernel-h" "gstring-h" "gcommon")
  ("pskernel" "gcommon")
  ("gstring" "gcommon" "gstring-h")
  ("dgo-h" "gcommon")
  ("gstate" "gkernel" "gkernel-h" "gcommon")
  )

(library engine
         ("types-h" kernel)
         ("vu1-macros" kernel)
         (library math
                  ("math" kernel)
                  ))
