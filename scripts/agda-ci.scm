#!/usr/bin/env scsh -s
!#

;; Run the independent Agda jobs concurrently. Separate compiler caches are
;; intentional: the agda2hs wrapper initializes its base library and Agda
;; data directory on first use, so sharing a cold cache would introduce a race.

(define workspace (working-directory))
(define cache-home
  (or (getenv "XDG_CACHE_HOME")
      (string-append workspace "/.cache")))

(define theorem-cache (string-append cache-home "/agda-theorems"))
(define learner-cache (string-append cache-home "/agda-learner"))

(if (not (= 0
            (run (mkdir "-p"
                        "build/agda2hs"
                        "build/ghc"
                        ,theorem-cache
                        ,learner-cache))))
    (exit 1))

(display "[scsh] starting theorem typecheck and learner extraction concurrently\n")

(define theorem-pid
  (with-cwd "FullCoupled"
    (& (env ,(string-append "XDG_CACHE_HOME=" theorem-cache)
            agda2hs
            --disable-backend
            TheoremsMonolith.agda))))

(define learner-pid
  (& (env ,(string-append "XDG_CACHE_HOME=" learner-cache)
          agda2hs
          FullCoupled/CanonicalLearnerMonolith.agda
          -o
          build/agda2hs)))

;; Always reap both children. A failed Agda job prevents the downstream GHC
;; check, but the other child is still allowed to finish cleanly.
(define theorem-status (wait theorem-pid))
(define learner-status (wait learner-pid))

(if (and (= theorem-status 0) (= learner-status 0))
    (begin
      (display "[scsh] both Agda jobs passed; checking extracted Haskell\n")
      (exit
        (run (ghc
               -fno-code
               -fforce-recomp
               -i./build/agda2hs
               -odir
               build/ghc
               -hidir
               build/ghc
               build/agda2hs/FullCoupled/CanonicalLearnerMonolith.hs))))
    (begin
      (display "[scsh] Agda job failed; skipping GHC check\n")
      (exit 1)))
