;; Run independent Agda checks concurrently, with isolated caches.
;; GHC validation follows successful learner extraction.

(run (mkdir -p "build/agda2hs" "build/ghc"))

(let* ((theorem
         (& (begin
              (chdir "FullCoupled")
              (exec-path "env"
                         "XDG_CACHE_HOME=/tmp/agda2hs-theorems"
                         "agda2hs"
                         "--disable-backend"
                         "TheoremsMonolith.agda"))))
       (learner
         (& (begin
              (exec-path "env"
                         "XDG_CACHE_HOME=/tmp/agda2hs-learner"
                         "agda2hs"
                         "FullCoupled/CanonicalLearnerMonolith.agda"
                         "-o"
                         "build/agda2hs"))))
       (theorem-status (wait theorem))
       (learner-status (wait learner)))
  (if (and (= theorem-status 0) (= learner-status 0))
      (exit
        (run (ghc
               "-fno-code"
               "-fforce-recomp"
               "-i./build/agda2hs"
               "-odir"
               "build/ghc"
               "-hidir"
               "build/ghc"
               "build/agda2hs/FullCoupled/CanonicalLearnerMonolith.hs")))
      (exit 1)))
