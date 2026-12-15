import ToNPairCalendar

/-! Identification of the slot FIFO with the two natural timer starts, and optimality. -/

namespace Handoff.Slots.Window
open Finset TrafficShaping.Timer
noncomputable section

/-- Identify both starts from the greedy specifications, not just their sum. -/
private theorem fifo_two_earliest {H D : ℕ} {a b : Fin H} {y : Trace H}
    {f : Assignment H} (hab : a < b) (hf : Matching D {a, b} y f)
    (firstMin : ∀ t ∈ y, a ≤ t → f a ≤ t)
    (secondMin : ∀ t ∈ y, b ≤ t → f a < t → f b ≤ t) :
    fifo {a, b} y a = f a ∧ fifo {a, b} y b = f b := by
  let F := fifo {a, b} y
  have ha : a ∈ ({a, b} : Trace H) := by simp
  have hb : b ∈ ({a, b} : Trace H) := by simp
  have hx : ({a, b} : Trace H).Nonempty := ⟨a, ha⟩
  have hmin : ({a, b} : Trace H).min' hx = a := by
    rw [min'_eq_iff]
    exact ⟨ha, by simp [hab.le]⟩
  have hstep : F a = first y a := by
    unfold F
    rw [fifo, dif_pos hx]
    simp only [hmin, if_true]
  have ok : Matching D {a, b} y F := (fifo_optimal hf).1
  have e : F a = f a := le_antisymm (hstep.le.trans (first_spec hf ha).2.2)
    (firstMin _ (ok.tick a ha) (ok.after a ha))
  have lt : f a < F b := by
    refine lt_of_le_of_ne (firstMin _ (ok.tick b hb) (hab.le.trans (ok.after b hb))) ?_
    exact fun h ↦ hab.ne (ok.distinct a ha b hb (e.trans h))
  refine ⟨e, le_antisymm ?_ (secondMin _ (ok.tick b hb) (ok.after b hb) lt)⟩
  have cost : delay {a, b} F ≤ delay {a, b} f := (fifo_optimal hf).2
  rw [delay, sum_pair hab.ne, delay, sum_pair hab.ne, e] at cost
  have := hf.after b hb
  change F b ≤ f b
  omega

variable {n : ℕ}

/-- The two starts agree separately on every pair. -/
theorem timer_fifo (hn : 3 ≤ n) {a b : Fin (pairWindow n).H} (hab : a < b) :
    (fifo {a, b} (timerCalendar n) a).val = Gap.first (Gap.timer n) a.val ∧
    (fifo {a, b} (timerCalendar n) b).val = Gap.second (Gap.timer n) a.val b.val := by
  obtain ⟨f, hf, he, he'⟩ := timer_pair_matching hn hab
  have h₁ := ((Gap.timer_service hn).1 a.val a.isLt).1.2.2.2
  have h₂ := ((Gap.timer_service hn).2 a.val b.val hab b.isLt).1.2.2.2
  have firstMin : ∀ t ∈ timerCalendar n, a ≤ t → f a ≤ t := by
    intro t ht hat
    change (f a).val ≤ t.val
    rw [he]
    exact h₁ _ ((mem_timerCalendar t).mp ht) hat
  have secondMin : ∀ t ∈ timerCalendar n, b ≤ t → f a < t → f b ≤ t := by
    intro t ht hbt hlt
    change (f b).val ≤ t.val
    rw [he']
    apply h₂ _ ((mem_timerCalendar t).mp ht)
    rw [← he]
    exact max_le hbt (show (f a).val + 1 ≤ t.val from hlt)
  obtain ⟨h, h'⟩ := fifo_two_earliest hab hf firstMin secondMin
  rw [h, h', he, he']
  exact ⟨rfl, rfl⟩

/-- Equality of the two integer triangular sums, before division. -/
theorem timer_fifo_total (hn : 3 ≤ n) :
    Gap.assignedTotal (horizon n) ((pairWindow n).fifoLeft (timerCalendar n))
      ((pairWindow n).fifoRight (timerCalendar n)) =
    Gap.assignedTotal (horizon n) (fun a _ ↦ Gap.first (Gap.timer n) a)
      (Gap.second (Gap.timer n)) := by
  unfold Gap.assignedTotal
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro a ha
  rw [mem_range] at ha hb
  have sa := (pairWindow n).slotOf_val (ha.trans hb)
  have sb := (pairWindow n).slotOf_val hb
  have lt : (pairWindow n).slotOf a < (pairWindow n).slotOf b := by omega
  obtain ⟨ea, eb⟩ := timer_fifo hn lt
  rw [fifoLeft, fifoRight, ea, eb, sa, sb]

theorem timer_score (hn : 3 ≤ n) :
    (pairWindow n).score (pairWindow n).uniformPairs (timerCalendar n) = timerW0 n := by
  have hs := (pairWindow n).servesPairs_of_universal (timer_universal hn)
  rw [uniformPairs_score _ hs]
  change (Gap.assignedTotal (horizon n) _ _ : ℝ) / _ = _
  rw [timer_fifo_total hn, (Gap.timer_assignment hn).2.2.2, Int.cast_natCast]
  rfl

/-- The concrete timer is a minimizing universal calendar in Theorem 2. -/
theorem timer_best (hn : 3 ≤ n) :
    (pairWindow n).Best (pairWindow n).uniformPairs (timerCalendar n) := by
  refine ⟨timerCalendar_card hn, timer_universal hn, ?_⟩
  intro y hy hu
  rw [timer_score hn]
  exact pair_score_lower hn (Nat.cast_inj.mp hy) ((pairWindow n).servesPairs_of_universal hu)

#print axioms timer_fifo
#print axioms timer_fifo_total
#print axioms timer_score
#print axioms timer_best
end
end Handoff.Slots.Window
