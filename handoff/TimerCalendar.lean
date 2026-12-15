import TimerPairs

/-! Compare with arbitrary calendars enumerated in increasing order and
arbitrary assignments, including assignments that know the future. -/

namespace Handoff.Gap
open Finset TrafficShaping.Timer

def balance (s : ℕ → ℕ) (j : ℕ) : ℤ :=
  5*j - (if j = 0 then 0 else (s (j-1) : ℤ) + 1)

def encode (s : ℕ → ℕ) (L : ℕ) :=
  (List.range L).map (fun i ↦ balance s (i+1) - balance s i)

def Ordered (s : ℕ → ℕ) (L : ℕ) := ∀ i j, i < j → j ≤ L → s i < s j

def Listed (s : ℕ → ℕ) (L t : ℕ) := ∃ i ≤ L, s i = t

/-- Only release times, distinctness and membership are needed for the lower bound. -/
def Assigned (s : ℕ → ℕ) (L H : ℕ) (f g : ℕ → ℕ → ℕ) :=
  ∀ a b, a < b → b < H →
    a ≤ f a b ∧ b ≤ g a b ∧ f a b ≠ g a b ∧ Listed s L (f a b) ∧ Listed s L (g a b)

def assignedTotal (H : ℕ) (f g : ℕ → ℕ → ℕ) : ℤ :=
  ∑ b ∈ range H, ∑ a ∈ range b, ((f a b : ℤ) - a + ((g a b : ℤ) - b))

variable {s : ℕ → ℕ} {L H : ℕ} {f g : ℕ → ℕ → ℕ}

lemma terminal (pos : 2 ≤ H) (ord : Ordered s (L+1)) (bd : ∀ i, i ≤ L+1 → s i < H)
    (svc : Assigned s (L+1) H f g) : s L = H-2 ∧ s (L+1) = H-1 := by
  obtain ⟨ha, hb, ne, ⟨i, hi, ei⟩, ⟨j, hj, ej⟩⟩ :=
    svc (H-2) (H-1) (by omega) (by omega)
  have := bd i hi
  have := bd j hj
  have := bd (L+1) le_rfl
  have := ord L (L+1) (by omega) le_rfl
  have hj' : j = L+1 := by
    by_contra he
    have := ord j (L+1) (by omega) le_rfl
    omega
  subst j
  have hi0 : i ≠ L+1 := by intro e; subst i; exact ne (ei.symm.trans ej)
  have hi' : i = L := by
    by_contra he
    have := ord i L (by omega) (by omega)
    omega
  subst i
  omega

@[simp] lemma encode_length (s : ℕ → ℕ) (L : ℕ) : (encode s L).length = L := by
  simp [encode]

lemma encode_valid (ord : Ordered s L) : Valid (encode s L) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hi
  cases i with
  | zero => simp [balance]; omega
  | succ i =>
    have := ord i (i+1) (by omega) (by omega)
    simp [balance]
    omega

lemma encode_prefix {j : ℕ} (hj : j ≤ L) :
    ((encode s L).take j).sum = balance s j := by
  rw [encode, ← List.map_take, List.take_range, min_eq_left hj, List.sum_range_sub]
  simp [balance]

lemma encode_tick (ord : Ordered s L) {i : ℕ} (hi : i < L) :
    tick (encode s L) i = s i := by
  have h := tick_prefix (encode_valid ord) i (by simpa using hi)
  rw [encode_prefix hi] at h
  simp [balance] at h
  omega

lemma encode_span (ord : Ordered s (L+1)) (p : s L = H-2) (pos : 2 ≤ H) :
    span (encode s (L+1)) = H := by
  have v := encode_valid ord
  have e := tick_last v
  rw [encode_length] at e
  have g : gap (encode s (L+1)) (L+1) = 1 := by
    rw [gap, List.getElem?_eq_none (by simp)]
    rfl
  have h := tick_gap v L (by simp)
  rw [encode_tick ord (by omega : L < L+1), g] at h
  omega

lemma encode_mem (ord : Ordered s (L+1)) (p : s L = H-2) (q : s (L+1) = H-1)
    (pos : 2 ≤ H) {t : ℕ} (mem : Listed s (L+1) t) : IsTick (encode s (L+1)) t := by
  obtain ⟨i, hi, rfl⟩ := mem
  refine ⟨i, by simpa using hi, ?_⟩
  rcases hi.eq_or_lt with rfl | lt
  · have h := tick_last (encode_valid ord)
    rw [encode_length, encode_span ord p pos] at h
    omega
  · exact encode_tick ord lt

/-- A lower bound against *any* B₀-tick calendar serving all pairs.
Tick indices run from 0 to 2n+1 inclusive. -/
theorem calendar_lower {n : ℕ} (hn : 3 ≤ n) (ord : Ordered s (2*n+1))
    (bd : ∀ i, i ≤ 2*n+1 → s i < horizon n)
    (svc : Assigned s (2*n+1) (horizon n) f g) :
    pairTotal (timer n) ≤ assignedTotal (horizon n) f g := by
  have pos : 2 ≤ horizon n := by unfold horizon; omega
  obtain ⟨p, q⟩ := terminal pos ord bd svc
  have v := encode_valid ord
  have e := encode_span ord p pos
  apply le_trans (timer_best hn v (encode_length _ _) e).1
  rw [pairTotal, e, assignedTotal]
  apply sum_le_sum
  intro b hb
  apply sum_le_sum
  intro a ha
  rw [mem_range] at ha hb
  obtain ⟨hf, hg, ne, mf, mg⟩ := svc a b ha hb
  have hb' : b < span (encode s (2*n+1)) := by rwa [e]
  have low := fifo_min v ha hb' (encode_mem ord p q pos mf) (encode_mem ord p q pos mg)
    hf hg ne
  have := (first_spec v (ha.trans hb')).2.1
  have := (second_spec v ha hb').2.1
  omega

theorem timer_assignment {n : ℕ} (hn : 3 ≤ n) :
    Ordered (tick (timer n)) (2*n+1) ∧
    (∀ i, i ≤ 2*n+1 → tick (timer n) i < horizon n) ∧
    Assigned (tick (timer n)) (2*n+1) (horizon n)
      (fun a _ ↦ first (timer n) a) (second (timer n)) ∧
    assignedTotal (horizon n) (fun a _ ↦ first (timer n) a) (second (timer n)) =
      (timerNumerator n : ℤ) := by
  have v := (timer_binary hn).valid
  rw [← timer_span hn, ← timer_length n]
  refine ⟨fun _ _ lt hi ↦ tick_ordered v lt hi, ?_, ?_, timer_total hn⟩
  · intro i hi
    have := tick_last v
    rcases hi.eq_or_lt with rfl | lt
    · omega
    · have := tick_ordered v lt le_rfl
      omega
  · intro a b hab hb
    have sf := first_spec v (hab.trans hb)
    have sg := second_spec v hab hb
    have := sg.2.1
    dsimp
    exact ⟨sf.2.1, by omega, by omega, sf.1, sg.1⟩

#print axioms timer_assignment
#print axioms calendar_lower
end Handoff.Gap
