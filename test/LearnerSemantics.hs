module Main where

import qualified FullCoupled.CanonicalLearnerMonolith as L

qOne :: Integer
qOne = 67108864

assertEqual :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEqual label expected actual =
  if expected == actual
    then pure ()
    else error (label ++ ": expected " ++ show expected ++ ", got " ++ show actual)

main :: IO ()
main = do
  -- Epsilon-greedy Expected SARSA over four dueling action advantages.
  -- Q26: epsilon = 0.05; advantages = [0, 1, 2, 3].
  assertEqual "expectedSarsa4"
    196293427
    (L.expectedSarsa4 qOne 3355443 0 qOne (2 * qOne) (3 * qOne))

  assertEqual "expectedDuelingAdvantage4"
    95630131
    (L.expectedDuelingAdvantage4 qOne 3355443 0 qOne (2 * qOne) (3 * qOne))

  -- The peak must include the current gradient, even when the previous
  -- peak decays to a smaller value.
  assertEqual "streamingPeakStep uses current gradient"
    (3 * qOne)
    (L.streamingPeakStep 26 (qOne `quot` 2) (4 * qOne) (3 * qOne))

  -- Normalize using the just-computed peak plus epsilon, in Q26.
  assertEqual "streamingNormalizeQ26"
    (qOne `quot` 2)
    (L.streamingNormalizeQ26 qOne qOne qOne)
