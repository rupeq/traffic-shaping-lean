import ToNPairBest
import Attain

/-! Uniform pairs at minimum idle cost, for all n ≥ 3. -/

namespace Handoff.Slots.Window
open TrafficShaping.Timer
noncomputable section

variable {n B : ℕ} {δ : ℝ}

/-- The subtraction in the natural numerator agrees with real subtraction in this range. -/
theorem timerW0_polynomial (hn : 3 ≤ n) :
    timerW0 n =
      (200 * (n : ℝ) ^ 2 + 60 * n - 116 + (if n = 3 then 8 else 0)) /
        ((10 * (n : ℝ) + 2) * (10 * n + 1)) := by
  have big : 116 ≤ 200 * n ^ 2 + 60 * n := by omega
  rw [timerW0, timerNumerator, Nat.cast_add, Nat.cast_sub big, horizon]
  push_cast
  rw [show 10 * (n : ℝ) + 2 - 1 = 10 * n + 1 by ring]

/-- Use Theorem 2 for necessity. Its existential optimizer has the same value as
the timer, which we can therefore use for the actual causal implementation. -/
theorem timer_theorem2 (hn : 3 ≤ n) (cap : 2 * n + 2 ≤ B) (lo : 0 ≤ δ) (hi : δ < 1) :
    let w := pairWindow n
    let π := w.uniformPairs
    let s := w.blend δ (timerCalendar n)
    (∀ z, w.Valid z B δ → (1 - δ) * w.B₀ ≤ w.T z 0 ∧
      (w.T z 0 = (1 - δ) * w.B₀ → w.AtMinimum z π δ (timerW0 n))) ∧
    w.Valid s B δ ∧ w.Causal s ∧ w.PrefixCausal s ∧ w.Attains s π δ (timerW0 n) := by
  let w := pairWindow n
  have budget : w.B₀ ≤ B := (pairWindow_budget n).le.trans cap
  obtain ⟨u, best, lower, _⟩ := w.theorem2 budget lo hi w.uniformPairs
  have ht := timer_best hn
  have eq : w.score w.uniformPairs u = timerW0 n := by
    rw [← timer_score hn]
    exact le_antisymm (best.least _ (by rw [size, ht.card]) ht.universal)
      (ht.least _ (by rw [size, best.card]) best.universal)
  rw [eq] at lower
  have att := ht.attains lo hi.le
  rw [timer_score hn] at att
  exact ⟨lower, ht.valid budget lo hi.le, ht.causal lo hi.le, w.blend_prefix _ _, att⟩

/-- The two successive minima, with a specific sender realizing both. -/
theorem timer_minima (hn : 3 ≤ n) (cap : 2 * n + 2 ≤ B) (lo : 0 ≤ δ) (hi : δ < 1) :
    let w := pairWindow n
    let s := w.blend δ (timerCalendar n)
    let idle := (1 - δ) * (2 * (n : ℝ) + 2)
    let waitOpt := (1 - δ) * timerW0 n
    w.Valid s B δ ∧ w.Causal s ∧ w.T s 0 = idle ∧ w.W s w.uniformPairs = waitOpt ∧
    ∀ online : Bool,
      IsLeast {v | ∃ z, w.admissible B δ online z ∧ w.T z 0 = v} idle ∧
      IsLeast {v | ∃ z, w.admissible B δ online z ∧ w.T z 0 = idle ∧
        w.W z w.uniformPairs = v} waitOpt := by
  obtain ⟨lower, valid, causal, _, att⟩ := timer_theorem2 hn cap lo hi
  have budget : ((pairWindow n).B₀ : ℝ) = 2 * (n : ℝ) + 2 := by
    rw [pairWindow_budget]
    push_cast
    rfl
  dsimp only
  rw [← budget]
  refine ⟨valid, causal, att.idle, att.waiting, ?_⟩
  intro online
  have ok : (pairWindow n).admissible B δ online
      ((pairWindow n).blend δ (timerCalendar n)) := ⟨valid, fun _ ↦ causal⟩
  refine ⟨⟨⟨_, ok, att.idle⟩, ?_⟩, ⟨⟨_, ok, att.idle, att.waiting⟩, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (lower z hz.1).1
  · rintro _ ⟨z, hz, hidle, rfl⟩
    exact ((lower z hz.1).2 hidle).waiting

/-- The uniform-pair corollary with the exact real polynomial and its n = 3 correction. -/
theorem uniformPairs_minima (hn : 3 ≤ n) (cap : 2 * n + 2 ≤ B) (lo : 0 ≤ δ) (hi : δ < 1) :
    let w := pairWindow n
    let s := w.blend δ (timerCalendar n)
    let idle := (1 - δ) * (2 * (n : ℝ) + 2)
    let W₀ := (200 * (n : ℝ) ^ 2 + 60 * n - 116 + (if n = 3 then 8 else 0)) /
      ((10 * (n : ℝ) + 2) * (10 * n + 1))
    w.Valid s B δ ∧ w.Causal s ∧ w.T s 0 = idle ∧ w.W s w.uniformPairs = (1 - δ) * W₀ ∧
    ∀ online : Bool,
      IsLeast {v | ∃ z, w.admissible B δ online z ∧ w.T z 0 = v} idle ∧
      IsLeast {v | ∃ z, w.admissible B δ online z ∧ w.T z 0 = idle ∧
        w.W z w.uniformPairs = v} ((1 - δ) * W₀) := by
  simpa only [timerW0_polynomial hn] using timer_minima hn cap lo hi

/-- The exceptional 32-slot case follows by specialization, with no enumeration. -/
theorem uniformPairs_minima_n3 (cap : 8 ≤ B) (lo : 0 ≤ δ) (hi : δ < 1) :
    let w := pairWindow 3
    let s := w.blend δ (timerCalendar 3)
    let idle := (1 - δ) * 8
    let waitOpt := (1 - δ) * (117 / 62)
    w.Valid s B δ ∧ w.Causal s ∧ w.T s 0 = idle ∧ w.W s w.uniformPairs = waitOpt ∧
    ∀ online : Bool,
      IsLeast {v | ∃ z, w.admissible B δ online z ∧ w.T z 0 = v} idle ∧
      IsLeast {v | ∃ z, w.admissible B δ online z ∧ w.T z 0 = idle ∧
        w.W z w.uniformPairs = v} waitOpt := by
  have b : 2 * ((3 : ℕ) : ℝ) + 2 = 8 := by norm_num
  simpa only [timerW0_n3, b] using timer_minima (n := 3) le_rfl cap lo hi

#print axioms timerW0_polynomial
#print axioms timer_theorem2
#print axioms timer_minima
#print axioms uniformPairs_minima
#print axioms uniformPairs_minima_n3
end
end Handoff.Slots.Window
