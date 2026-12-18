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
                  ("vector-h" kernel)
                  ("gravity-h" "types-h" kernel)
                  ("bounding-box-h" "vector-h" kernel)
                  ("matrix-h" "vector-h" kernel)
                  ("quaternion-h" "vector-h" kernel)
                  ("euler-h" "vector-h" kernel)
                  ("transform-h" "vector-h" kernel)
                  ))
