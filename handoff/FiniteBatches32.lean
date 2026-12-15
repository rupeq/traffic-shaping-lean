import FiniteAudit32

/-! Independent kernel certificates for the service, prefix and TV tests. -/

namespace TrafficShaping.Audit32

private theorem four (a : Nat) (h0 : batch a 0 = true) (h1 : batch a 1 = true)
    (h2 : batch a 2 = true) (h3 : batch a 3 = true) :
    (List.range 4).all (batch a) = true := by
  change [0, 1, 2, 3].all (batch a) = true
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, Bool.and_true]

private theorem b0_0 : batch 0 0 = true := by decide +kernel
private theorem b0_1 : batch 0 1 = true := by decide +kernel
private theorem b0_2 : batch 0 2 = true := by decide +kernel
private theorem b0_3 : batch 0 3 = true := by decide +kernel
private theorem checked0 : (List.range 4).all (batch 0) = true :=
  four 0 b0_0 b0_1 b0_2 b0_3

private theorem b1_0 : batch 1 0 = true := by decide +kernel
private theorem b1_1 : batch 1 1 = true := by decide +kernel
private theorem b1_2 : batch 1 2 = true := by decide +kernel
private theorem b1_3 : batch 1 3 = true := by decide +kernel
private theorem checked1 : (List.range 4).all (batch 1) = true :=
  four 1 b1_0 b1_1 b1_2 b1_3

private theorem b2_0 : batch 2 0 = true := by decide +kernel
private theorem b2_1 : batch 2 1 = true := by decide +kernel
private theorem b2_2 : batch 2 2 = true := by decide +kernel
private theorem b2_3 : batch 2 3 = true := by decide +kernel
private theorem checked2 : (List.range 4).all (batch 2) = true :=
  four 2 b2_0 b2_1 b2_2 b2_3

private theorem b3_0 : batch 3 0 = true := by decide +kernel
private theorem b3_1 : batch 3 1 = true := by decide +kernel
private theorem b3_2 : batch 3 2 = true := by decide +kernel
private theorem b3_3 : batch 3 3 = true := by decide +kernel
private theorem checked3 : (List.range 4).all (batch 3) = true :=
  four 3 b3_0 b3_1 b3_2 b3_3

private theorem b4_0 : batch 4 0 = true := by decide +kernel
private theorem b4_1 : batch 4 1 = true := by decide +kernel
private theorem b4_2 : batch 4 2 = true := by decide +kernel
private theorem b4_3 : batch 4 3 = true := by decide +kernel
private theorem checked4 : (List.range 4).all (batch 4) = true :=
  four 4 b4_0 b4_1 b4_2 b4_3

private theorem b5_0 : batch 5 0 = true := by decide +kernel
private theorem b5_1 : batch 5 1 = true := by decide +kernel
private theorem b5_2 : batch 5 2 = true := by decide +kernel
private theorem b5_3 : batch 5 3 = true := by decide +kernel
private theorem checked5 : (List.range 4).all (batch 5) = true :=
  four 5 b5_0 b5_1 b5_2 b5_3

private theorem b6_0 : batch 6 0 = true := by decide +kernel
private theorem b6_1 : batch 6 1 = true := by decide +kernel
private theorem b6_2 : batch 6 2 = true := by decide +kernel
private theorem b6_3 : batch 6 3 = true := by decide +kernel
private theorem checked6 : (List.range 4).all (batch 6) = true :=
  four 6 b6_0 b6_1 b6_2 b6_3

private theorem b7_0 : batch 7 0 = true := by decide +kernel
private theorem b7_1 : batch 7 1 = true := by decide +kernel
private theorem b7_2 : batch 7 2 = true := by decide +kernel
private theorem b7_3 : batch 7 3 = true := by decide +kernel
private theorem checked7 : (List.range 4).all (batch 7) = true :=
  four 7 b7_0 b7_1 b7_2 b7_3

private theorem b8_0 : batch 8 0 = true := by decide +kernel
private theorem b8_1 : batch 8 1 = true := by decide +kernel
private theorem b8_2 : batch 8 2 = true := by decide +kernel
private theorem checked8 : (List.range 4).all (batch 8) = true :=
  four 8 b8_0 b8_1 b8_2 (by decide)

private theorem b9_0 : batch 9 0 = true := by decide +kernel
private theorem b9_1 : batch 9 1 = true := by decide +kernel
private theorem b9_2 : batch 9 2 = true := by decide +kernel
private theorem checked9 : (List.range 4).all (batch 9) = true :=
  four 9 b9_0 b9_1 b9_2 (by decide)

private theorem b10_0 : batch 10 0 = true := by decide +kernel
private theorem b10_1 : batch 10 1 = true := by decide +kernel
private theorem b10_2 : batch 10 2 = true := by decide +kernel
private theorem checked10 : (List.range 4).all (batch 10) = true :=
  four 10 b10_0 b10_1 b10_2 (by decide)

private theorem b11_0 : batch 11 0 = true := by decide +kernel
private theorem b11_1 : batch 11 1 = true := by decide +kernel
private theorem b11_2 : batch 11 2 = true := by decide +kernel
private theorem checked11 : (List.range 4).all (batch 11) = true :=
  four 11 b11_0 b11_1 b11_2 (by decide)

private theorem b12_0 : batch 12 0 = true := by decide +kernel
private theorem b12_1 : batch 12 1 = true := by decide +kernel
private theorem b12_2 : batch 12 2 = true := by decide +kernel
private theorem checked12 : (List.range 4).all (batch 12) = true :=
  four 12 b12_0 b12_1 b12_2 (by decide)

private theorem b13_0 : batch 13 0 = true := by decide +kernel
private theorem b13_1 : batch 13 1 = true := by decide +kernel
private theorem b13_2 : batch 13 2 = true := by decide +kernel
private theorem checked13 : (List.range 4).all (batch 13) = true :=
  four 13 b13_0 b13_1 b13_2 (by decide)

private theorem b14_0 : batch 14 0 = true := by decide +kernel
private theorem b14_1 : batch 14 1 = true := by decide +kernel
private theorem b14_2 : batch 14 2 = true := by decide +kernel
private theorem checked14 : (List.range 4).all (batch 14) = true :=
  four 14 b14_0 b14_1 b14_2 (by decide)

private theorem b15_0 : batch 15 0 = true := by decide +kernel
private theorem b15_1 : batch 15 1 = true := by decide +kernel
private theorem b15_2 : batch 15 2 = true := by decide +kernel
private theorem checked15 : (List.range 4).all (batch 15) = true :=
  four 15 b15_0 b15_1 b15_2 (by decide)

private theorem b16_0 : batch 16 0 = true := by decide +kernel
private theorem b16_1 : batch 16 1 = true := by decide +kernel
private theorem checked16 : (List.range 4).all (batch 16) = true :=
  four 16 b16_0 b16_1 (by decide) (by decide)

private theorem b17_0 : batch 17 0 = true := by decide +kernel
private theorem b17_1 : batch 17 1 = true := by decide +kernel
private theorem checked17 : (List.range 4).all (batch 17) = true :=
  four 17 b17_0 b17_1 (by decide) (by decide)

private theorem b18_0 : batch 18 0 = true := by decide +kernel
private theorem b18_1 : batch 18 1 = true := by decide +kernel
private theorem checked18 : (List.range 4).all (batch 18) = true :=
  four 18 b18_0 b18_1 (by decide) (by decide)

private theorem b19_0 : batch 19 0 = true := by decide +kernel
private theorem b19_1 : batch 19 1 = true := by decide +kernel
private theorem checked19 : (List.range 4).all (batch 19) = true :=
  four 19 b19_0 b19_1 (by decide) (by decide)

private theorem b20_0 : batch 20 0 = true := by decide +kernel
private theorem b20_1 : batch 20 1 = true := by decide +kernel
private theorem checked20 : (List.range 4).all (batch 20) = true :=
  four 20 b20_0 b20_1 (by decide) (by decide)

private theorem b21_0 : batch 21 0 = true := by decide +kernel
private theorem b21_1 : batch 21 1 = true := by decide +kernel
private theorem checked21 : (List.range 4).all (batch 21) = true :=
  four 21 b21_0 b21_1 (by decide) (by decide)

private theorem b22_0 : batch 22 0 = true := by decide +kernel
private theorem b22_1 : batch 22 1 = true := by decide +kernel
private theorem checked22 : (List.range 4).all (batch 22) = true :=
  four 22 b22_0 b22_1 (by decide) (by decide)

private theorem b23_0 : batch 23 0 = true := by decide +kernel
private theorem b23_1 : batch 23 1 = true := by decide +kernel
private theorem checked23 : (List.range 4).all (batch 23) = true :=
  four 23 b23_0 b23_1 (by decide) (by decide)

private theorem b24_0 : batch 24 0 = true := by decide +kernel
private theorem checked24 : (List.range 4).all (batch 24) = true :=
  four 24 b24_0 (by decide) (by decide) (by decide)

private theorem b25_0 : batch 25 0 = true := by decide +kernel
private theorem checked25 : (List.range 4).all (batch 25) = true :=
  four 25 b25_0 (by decide) (by decide) (by decide)

private theorem b26_0 : batch 26 0 = true := by decide +kernel
private theorem checked26 : (List.range 4).all (batch 26) = true :=
  four 26 b26_0 (by decide) (by decide) (by decide)

private theorem b27_0 : batch 27 0 = true := by decide +kernel
private theorem checked27 : (List.range 4).all (batch 27) = true :=
  four 27 b27_0 (by decide) (by decide) (by decide)

private theorem b28_0 : batch 28 0 = true := by decide +kernel
private theorem checked28 : (List.range 4).all (batch 28) = true :=
  four 28 b28_0 (by decide) (by decide) (by decide)

private theorem b29_0 : batch 29 0 = true := by decide +kernel
private theorem checked29 : (List.range 4).all (batch 29) = true :=
  four 29 b29_0 (by decide) (by decide) (by decide)

private theorem b30_0 : batch 30 0 = true := by decide +kernel
private theorem checked30 : (List.range 4).all (batch 30) = true :=
  four 30 b30_0 (by decide) (by decide) (by decide)

private theorem b31_0 : batch 31 0 = true := by decide +kernel
private theorem checked31 : (List.range 4).all (batch 31) = true :=
  four 31 b31_0 (by decide) (by decide) (by decide)

private theorem b32_0 : batch 32 0 = true := by decide +kernel
private theorem checked32 : (List.range 4).all (batch 32) = true :=
  four 32 b32_0 (by decide) (by decide) (by decide)

theorem batches_checked :
    (List.range 33).all (fun a ↦ (List.range 4).all (batch a)) = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32].all (fun a ↦ (List.range 4).all (batch a)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    checked0, checked1, checked2, checked3, checked4, checked5, checked6,
    checked7, checked8, checked9, checked10, checked11, checked12, checked13,
    checked14, checked15, checked16, checked17, checked18, checked19, checked20,
    checked21, checked22, checked23, checked24, checked25, checked26, checked27,
    checked28, checked29, checked30, checked31, checked32]

#print axioms batches_checked
end TrafficShaping.Audit32

