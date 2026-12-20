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
                  ("geometry-h" "quaternion-h" "vector-h" kernel)
                  ("trigonometry-h" "vector-h" kernel)
                  ("transformq-h" "trigonometry-h" "types-h" "vector-h" "transform-h" "quaternion-h" kernel)
                  ("bounding-box" "bounding-box-h")
                  ("matrix" "matrix-h" "trigonometry-h")
                  ("transform" "transform-h" "matrix")
                  ("quaternion" "geometry-h" "quaternion-h" "matrix" "math")
                  ("euler" "euler-h" "quaternion")
                  ("geometry" "types-h" "geometry-h" "quaternion" "vector-h")
                  ("trigonometry" "trigonometry-h" "types-h" "math")
                  ("vector" "vector-h")
                  )
         (library sound
                  ("gsound-h" "types-h" "vector-h"))
         (library ps2
                  ("timer-h" "types-h" "math")
                  ("timer" "timer-h")
                  ("vif-h" kernel)
                  "dma-h"
                  ("video-h" kernel))
         (library gfx
                  ("vu1-user-h" kernel))
         (library dma
                  ("dma-h" kernel)))
