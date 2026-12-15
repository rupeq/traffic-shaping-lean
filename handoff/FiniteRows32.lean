import FiniteModel32

/-! Pair wait certificates. Each row has a fixed first release. Column k is
the total over labels for b = a + 1 + k. Values are checked against fullLoop. -/

namespace TrafficShaping
namespace PairChecks

def row0 : List Nat :=
  [90, 81, 72, 63, 54, 45, 40, 40, 60, 51, 46, 42, 42, 54, 50, 41,
   42, 54, 49, 45, 36, 52, 51, 42, 39, 55, 58, 49, 40, 31, 31]

theorem waits_0 : waitsFrom 0 = row0 := by decide +kernel

def row1 : List Nat :=
  [72, 63, 54, 45, 36, 31, 31, 51, 42, 37, 33, 33, 45, 41, 32, 33,
   45, 40, 36, 27, 43, 42, 33, 30, 46, 49, 40, 31, 22, 22]

theorem waits_1 : waitsFrom 1 = row1 := by decide +kernel

def row2 : List Nat :=
  [54, 45, 36, 27, 22, 22, 42, 33, 28, 24, 24, 36, 32, 23, 24, 36,
   31, 27, 18, 34, 33, 24, 21, 37, 40, 31, 22, 13, 13]

theorem waits_2 : waitsFrom 2 = row2 := by decide +kernel

def row3 : List Nat :=
  [42, 33, 24, 19, 14, 34, 25, 24, 20, 16, 28, 28, 19, 15, 27, 26,
   22, 13, 25, 28, 19, 16, 27, 34, 25, 16, 7, 7]

theorem waits_3 : waitsFrom 3 = row3 := by decide +kernel

def row4 : List Nat :=
  [47, 38, 29, 20, 35, 26, 25, 21, 21, 29, 29, 20, 21, 29, 28, 24,
   15, 27, 30, 21, 18, 29, 36, 27, 18, 9, 9]

theorem waits_4 : waitsFrom 4 = row4 := by decide +kernel

def row5 : List Nat :=
  [73, 64, 55, 46, 37, 36, 32, 32, 39, 39, 30, 31, 39, 38, 34, 25,
   37, 40, 31, 28, 40, 47, 38, 29, 20, 20]

theorem waits_5 : waitsFrom 5 = row5 := by decide +kernel

def row6 : List Nat :=
  [61, 52, 43, 34, 29, 25, 25, 37, 33, 24, 25, 37, 32, 28, 19, 35,
   34, 25, 22, 38, 41, 32, 23, 14, 14]

theorem waits_6 : waitsFrom 6 = row6 := by decide +kernel

def row7 : List Nat :=
  [51, 42, 33, 24, 20, 20, 32, 27, 18, 19, 31, 30, 21, 12, 28, 31,
   22, 13, 29, 36, 27, 18, 9, 9]

theorem waits_7 : waitsFrom 7 = row7 := by decide +kernel

def row8 : List Nat :=
  [47, 38, 29, 20, 16, 28, 28, 19, 15, 27, 26, 22, 13, 25, 28, 19,
   16, 27, 34, 25, 16, 7, 7]

theorem waits_8 : waitsFrom 8 = row8 := by decide +kernel

def row9 : List Nat :=
  [81, 72, 63, 54, 45, 45, 36, 37, 45, 44, 40, 31, 43, 46, 37, 34,
   46, 53, 44, 35, 26, 26]

theorem waits_9 : waitsFrom 9 = row9 := by decide +kernel

def row10 : List Nat :=
  [63, 54, 45, 36, 36, 27, 28, 36, 35, 31, 22, 34, 37, 28, 25, 37,
   44, 35, 26, 17, 17]

theorem waits_10 : waitsFrom 10 = row10 := by decide +kernel

def row11 : List Nat :=
  [60, 51, 42, 33, 24, 25, 37, 36, 27, 18, 34, 37, 28, 19, 35, 42,
   33, 24, 15, 15]

theorem waits_11 : waitsFrom 11 = row11 := by decide +kernel

def row12 : List Nat :=
  [48, 39, 30, 21, 17, 29, 28, 24, 15, 27, 30, 21, 18, 29, 36, 27,
   18, 9, 9]

theorem waits_12 : waitsFrom 12 = row12 := by decide +kernel

def row13 : List Nat :=
  [47, 38, 29, 20, 28, 27, 23, 14, 26, 29, 20, 17, 28, 35, 26, 17,
   8, 8]

theorem waits_13 : waitsFrom 13 = row13 := by decide +kernel

def row14 : List Nat :=
  [69, 60, 51, 42, 37, 33, 24, 40, 39, 30, 27, 43, 46, 37, 28, 19,
   19]

theorem waits_14 : waitsFrom 14 = row14 := by decide +kernel

def row15 : List Nat :=
  [66, 57, 48, 39, 30, 21, 37, 40, 31, 22, 38, 45, 36, 27, 18, 18]

theorem waits_15 : waitsFrom 15 = row15 := by decide +kernel

def row16 : List Nat :=
  [48, 39, 30, 21, 12, 28, 31, 22, 13, 29, 36, 27, 18, 9, 9]

theorem waits_16 : waitsFrom 16 = row16 := by decide +kernel

def row17 : List Nat :=
  [45, 36, 27, 18, 26, 29, 20, 17, 28, 35, 26, 17, 8, 8]

theorem waits_17 : waitsFrom 17 = row17 := by decide +kernel

def row18 : List Nat :=
  [67, 58, 49, 40, 39, 30, 27, 43, 46, 37, 28, 19, 19]

theorem waits_18 : waitsFrom 18 = row18 := by decide +kernel

def row19 : List Nat :=
  [65, 56, 47, 38, 29, 26, 42, 45, 36, 27, 18, 18]

theorem waits_19 : waitsFrom 19 = row19 := by decide +kernel

def row20 : List Nat :=
  [52, 43, 34, 25, 16, 32, 39, 30, 21, 12, 12]

theorem waits_20 : waitsFrom 20 = row20 := by decide +kernel

def row21 : List Nat :=
  [34, 25, 16, 7, 23, 30, 21, 12, 3, 3]

theorem waits_21 : waitsFrom 21 = row21 := by decide +kernel

def row22 : List Nat :=
  [68, 59, 50, 41, 44, 35, 26, 17, 17]

theorem waits_22 : waitsFrom 22 = row22 := by decide +kernel

def row23 : List Nat :=
  [74, 65, 56, 47, 38, 29, 20, 20]

theorem waits_23 : waitsFrom 23 = row23 := by decide +kernel

def row24 : List Nat :=
  [56, 47, 38, 29, 20, 11, 11]

theorem waits_24 : waitsFrom 24 = row24 := by decide +kernel

def row25 : List Nat :=
  [40, 31, 22, 13, 4, 4]

theorem waits_25 : waitsFrom 25 = row25 := by decide +kernel

def row26 : List Nat :=
  [52, 43, 34, 25, 20]

theorem waits_26 : waitsFrom 26 = row26 := by decide +kernel

def row27 : List Nat :=
  [54, 45, 36, 27]

theorem waits_27 : waitsFrom 27 = row27 := by decide +kernel

def row28 : List Nat :=
  [36, 27, 18]

theorem waits_28 : waitsFrom 28 = row28 := by decide +kernel

def row29 : List Nat :=
  [18, 9]

theorem waits_29 : waitsFrom 29 = row29 := by decide +kernel

def row30 : List Nat :=
  [0]

theorem waits_30 : waitsFrom 30 = row30 := by decide +kernel

def row31 : List Nat :=
  []

theorem waits_31 : waitsFrom 31 = row31 := by decide +kernel

def waitRows : List (List Nat) :=
  [row0, row1, row2, row3, row4, row5, row6, row7,
   row8, row9, row10, row11, row12, row13, row14, row15,
   row16, row17, row18, row19, row20, row21, row22, row23,
   row24, row25, row26, row27, row28, row29, row30, row31]

private theorem cons_eq {x y : List Nat} {xs ys : List (List Nat)}
    (e : x = y) (es : xs = ys) : x :: xs = y :: ys := by rw [e, es]

theorem rows_checked : (List.range 32).map waitsFrom = waitRows := by
  exact
    cons_eq waits_0 <|
    cons_eq waits_1 <|
    cons_eq waits_2 <|
    cons_eq waits_3 <|
    cons_eq waits_4 <|
    cons_eq waits_5 <|
    cons_eq waits_6 <|
    cons_eq waits_7 <|
    cons_eq waits_8 <|
    cons_eq waits_9 <|
    cons_eq waits_10 <|
    cons_eq waits_11 <|
    cons_eq waits_12 <|
    cons_eq waits_13 <|
    cons_eq waits_14 <|
    cons_eq waits_15 <|
    cons_eq waits_16 <|
    cons_eq waits_17 <|
    cons_eq waits_18 <|
    cons_eq waits_19 <|
    cons_eq waits_20 <|
    cons_eq waits_21 <|
    cons_eq waits_22 <|
    cons_eq waits_23 <|
    cons_eq waits_24 <|
    cons_eq waits_25 <|
    cons_eq waits_26 <|
    cons_eq waits_27 <|
    cons_eq waits_28 <|
    cons_eq waits_29 <|
    cons_eq waits_30 <|
    cons_eq waits_31 <|
    rfl

#print axioms rows_checked
end PairChecks
end TrafficShaping

