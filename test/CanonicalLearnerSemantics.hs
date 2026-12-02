module Main (main) where

import Data.Bits (shiftL)
import qualified FullCoupled.CanonicalLearnerMonolith as Learner

assertEqual :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEqual label expected actual
  | expected == actual = pure ()
  | otherwise = error (label ++ ": expected " ++ show expected ++ ", got " ++ show actual)

main :: IO ()
main = do
  let one = shiftL 1 26
      firstGradientOnly =
        Learner.magStep4 26 0 0 0 False 0 0 one one 0 one one 1
      cancellingGradients =
        Learner.magStep4 26 0 0 0 False 0 0 one one (negate one) one one 1
      cancellingGradientsCoupled =
        Learner.magStep4 26 0 0 0 True 0 0 one one (negate one) one one 1
  assertEqual "first gradient contribution reaches optimizer" (one - 1, one) firstGradientOnly
  assertEqual "decoupled branch sums both gradient contributions" (0, 0) cancellingGradients
  assertEqual "coupled branch sums both gradient contributions" (0, 0) cancellingGradientsCoupled
