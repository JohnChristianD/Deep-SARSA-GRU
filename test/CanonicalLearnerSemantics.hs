module Main (main) where

import Data.Bits (shiftL)
import qualified FullCoupled.CanonicalLearnerMonolith as Learner
import CRNPhilox (philox4x32_10, pairedWord)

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

  let zeroCounter = (0, 0, 0, 0)
      zeroKey = (0, 0)
      expectedPhilox = (0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8)
      pairedAddress = (7, 11, 3, 19)
      otherAddress = (7, 11, 4, 19)
  assertEqual "Philox4x32-10 zero known-answer vector" expectedPhilox
    (philox4x32_10 zeroCounter zeroKey)
  assertEqual "paired CRN address is stable" (pairedWord (3, 5) pairedAddress)
    (pairedWord (3, 5) pairedAddress)
  if pairedWord (3, 5) pairedAddress == pairedWord (3, 5) otherAddress
    then error "domain-separated CRN addresses unexpectedly collided"
    else pure ()
