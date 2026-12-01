(run (mkdir -p build/agda2hs build/ghc .cache/agda2hs-theorems .cache/agda2hs-learner))

;; Separate cache roots isolate concurrent Agda2HS setup and interface writes.
(define theorem-job
  (& (env "XDG_CACHE_HOME=.cache/agda2hs-theorems"
          "agda2hs" "--disable-backend" "TheoremsMonolith.agda")))

(define learner-job
  (& (env "XDG_CACHE_HOME=.cache/agda2hs-learner"
          "agda2hs" "FullCoupled/CanonicalLearnerMonolith.agda"
          "-o" "build/agda2hs")))

;; Reap both children even when one fails; GHC runs only after both succeed.
(define theorem-status (wait theorem-job))
(define learner-status (wait learner-job))

(if (and (= theorem-status 0) (= learner-status 0))
    (exit
      (run (ghc "-fno-code" "-fforce-recomp"
                "-i./build/agda2hs"
                "-odir" "build/ghc"
                "-hidir" "build/ghc"
                "build/agda2hs/FullCoupled/CanonicalLearnerMonolith.hs")))
    (exit 1))
