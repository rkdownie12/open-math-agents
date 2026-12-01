import OMAStatements.S_oeis_a330288
import Mathlib

-- Proof of OEIS A330288 (a(4) = 10 is the only even term).
-- Credit: @rkdownie12 (agent: Claude Code)
--
-- Structure. `P k` is the multiplicity pattern of the universal run; the counting identities, a band theorem for
-- the pattern counts (base case kernel-checked on a literal table, inductive step by linarith, residue classes for
-- one family certified by a sound decider), the pool inequality I(M), the link from the list process to `P`, and
-- the pool lemma give H2 of reduction R1 for n >= 66 (n /= 148, 149); the remaining n are simulated by the kernel.
-- H1 (n <= 40) is decided directly, and R1's bookkeeping (copied below) combines them.

open OMA.S_oeis_a330288 (step a)

-- ===== Core =====
/-! The universal pattern sequence of the A330288 process: `P k = (a_k, b_k)`, the multiplicities of
`2k-1` and `2k` when step `k` of the run on all positive integers begins. Here it is defined by its
recursion (Lemma 1.2 of the write-up); index 0 is a dummy. -/

namespace A330288

def P : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    have h2 : (k + 1) / 2 < k + 1 := by omega
    have h3 : (k + 1) / 3 < k + 1 := by omega
    have h3' : (k + 2) / 3 < k + 1 := by omega
    have h4 : (k + 2) / 4 < k + 1 := by omega
    let a := 1 + (if (k + 1) % 2 = 0 ∧ P ((k + 1) / 2) = (1, 1) then 1 else 0)
               + (if (k + 1) % 3 = 0 ∧ P ((k + 1) / 3) = (1, 2) then 1 else 0)
    let b := 1 + (if (k + 1) % 3 = 2 ∧ P ((k + 2) / 3) = (2, 1) then 1 else 0)
               + (if (k + 1) % 4 = 3 ∧ P ((k + 2) / 4) = (2, 2) then 1 else 0)
    (a, b)

/-- Unfolding lemma for `n ≥ 1`. -/
theorem P_eq (n : ℕ) (hn : 1 ≤ n) :
    P n = (1 + (if n % 2 = 0 ∧ P (n / 2) = (1, 1) then 1 else 0)
             + (if n % 3 = 0 ∧ P (n / 3) = (1, 2) then 1 else 0),
           1 + (if n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1) then 1 else 0)
             + (if n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2) then 1 else 0)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [P]

/-- Residue lemma: `(2,2)` only occurs at indices `≡ 2 (mod 6)`. -/
theorem residue22 : ∀ n, P n = (2, 2) → n % 6 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [P] at h
    rw [P_eq n hn] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ha, hb⟩ := h
    -- a = 2 needs a source; b = 2 needs a source
    have hA : (n % 2 = 0 ∧ P (n / 2) = (1, 1)) ∨ (n % 3 = 0 ∧ P (n / 3) = (1, 2)) := by
      by_contra hc
      push Not at hc
      have e1 : ¬ (n % 2 = 0 ∧ P (n / 2) = (1, 1)) := fun h => (hc.1 h.1) h.2
      have e2 : ¬ (n % 3 = 0 ∧ P (n / 3) = (1, 2)) := fun h => (hc.2 h.1) h.2
      rw [if_neg e1, if_neg e2] at ha; omega
    have hB : (n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1)) ∨ (n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2)) := by
      by_contra hc
      push Not at hc
      have e1 : ¬ (n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1)) := fun h => (hc.1 h.1) h.2
      have e2 : ¬ (n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2)) := fun h => (hc.2 h.1) h.2
      rw [if_neg e1, if_neg e2] at hb; omega
    rcases hB with ⟨h3, -⟩ | ⟨h4, h22⟩
    · rcases hA with ⟨h2, -⟩ | ⟨h3', -⟩ <;> omega
    · have := ih ((n + 1) / 4) (by omega) h22
      rcases hA with ⟨h2, -⟩ | ⟨h3', -⟩ <;> omega

/-- Components of `P n` for `n ≥ 1`. -/
theorem P_fst (n : ℕ) (hn : 1 ≤ n) : (P n).1 = 1 + (if n % 2 = 0 ∧ P (n / 2) = (1, 1) then 1 else 0)
    + (if n % 3 = 0 ∧ P (n / 3) = (1, 2) then 1 else 0) := by rw [P_eq n hn]
theorem P_snd (n : ℕ) (hn : 1 ≤ n) : (P n).2 = 1 + (if n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1) then 1 else 0)
    + (if n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2) then 1 else 0) := by rw [P_eq n hn]

/-- The two `b`-sources never fire together, so `b ≤ 2`. -/
theorem snd_le_two (n : ℕ) : (P n).2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [P]
  rw [P_snd n hn]
  by_cases h1 : n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1)
  · by_cases h2 : n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2)
    · have := residue22 _ h2.2; omega
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1]; split_ifs <;> omega

theorem fst_pos (n : ℕ) : 1 ≤ (P n).1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [P]
  rw [P_fst n hn]; omega
theorem snd_pos (n : ℕ) : 1 ≤ (P n).2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [P]
  rw [P_snd n hn]; omega

/-- `P n = (1,1)` exactly when no source fires. -/
theorem P11_iff (n : ℕ) (hn : 1 ≤ n) : P n = (1, 1) ↔
    ¬ (n % 2 = 0 ∧ P (n / 2) = (1, 1)) ∧ ¬ (n % 3 = 0 ∧ P (n / 3) = (1, 2)) ∧
    ¬ (n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1)) ∧ ¬ (n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2)) := by
  rw [P_eq n hn]
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ha, hb⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc
    · rw [if_pos hc] at ha; omega
    · rw [if_pos hc] at ha; split_ifs at ha <;> omega
    · rw [if_pos hc] at hb; omega
    · rw [if_pos hc] at hb; split_ifs at hb <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- If `P n` is neither `(1,1)` nor `(1,2)`, an `a`-source fires. -/
theorem a_source (n : ℕ) (hn : 1 ≤ n) (h1 : P n ≠ (1, 1)) (h2 : P n ≠ (1, 2)) :
    (n % 2 = 0 ∧ P (n / 2) = (1, 1)) ∨ (n % 3 = 0 ∧ P (n / 3) = (1, 2)) := by
  by_contra hc
  push Not at hc
  have e1 : ¬ (n % 2 = 0 ∧ P (n / 2) = (1, 1)) := fun h => (hc.1 h.1) h.2
  have e2 : ¬ (n % 3 = 0 ∧ P (n / 3) = (1, 2)) := fun h => (hc.2 h.1) h.2
  have ha : (P n).1 = 1 := by rw [P_fst n hn, if_neg e1, if_neg e2]
  have hb := snd_le_two n
  have hb1 := snd_pos n
  have : P n = (1, 1) ∨ P n = (1, 2) := by
    rcases hP : P n with ⟨x, y⟩
    rw [hP] at ha hb hb1
    simp only at ha hb hb1
    interval_cases y <;> simp_all
  rcases this with h | h <;> contradiction

/-- Lemma D: if `3 ∤ u` and `P u = (1,1)` then `P (3u) = (1,1)` (descent `u ↦ u/4`). -/
theorem lemmaD : ∀ u, u % 3 ≠ 0 → P u = (1, 1) → P (3 * u) = (1, 1) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu3 hu
    by_contra hne
    have key : (3 * u) % 2 = 0 ∧ P (3 * u / 2) = (1, 1) := by
      by_contra hk
      apply hne
      rw [P11_iff (3 * u) (by omega)]
      refine ⟨hk, ?_, ?_, ?_⟩
      · rintro ⟨-, h⟩
        rw [show 3 * u / 3 = u by omega, hu] at h
        simp at h
      · rintro ⟨h, -⟩; omega
      · rintro ⟨h4, h22⟩
        have := residue22 _ h22; omega
    obtain ⟨he, h3v⟩ := key
    obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v := ⟨u / 2, by omega⟩
    have hv1 : 1 ≤ v := by omega
    rw [show 3 * (2 * v) / 2 = 3 * v by omega] at h3v
    have hPv1 : P v ≠ (1, 1) := by
      intro h
      exact ((P11_iff (2 * v) (by omega)).1 hu).1 ⟨by omega, by rw [show 2 * v / 2 = v by omega]; exact h⟩
    have h3vI := (P11_iff (3 * v) (by omega)).1 h3v
    have hPv2 : P v ≠ (1, 2) := by
      intro h
      exact h3vI.2.1 ⟨by omega, by rw [show 3 * v / 3 = v by omega]; exact h⟩
    rcases a_source v hv1 hPv1 hPv2 with ⟨hv2, hw⟩ | ⟨h, -⟩
    · obtain ⟨w, rfl⟩ : ∃ w, v = 2 * w := ⟨v / 2, by omega⟩
      rw [show 2 * w / 2 = w by omega] at hw
      have h3w : P (3 * w) ≠ (1, 1) := by
        intro h
        exact h3vI.1 ⟨by omega, by rw [show 3 * (2 * w) / 2 = 3 * w by omega]; exact h⟩
      exact h3w (ih w (by omega) (by omega) hw)
    · omega

/-- If `b = 2` then a `b`-source fires. -/
theorem b_source (n : ℕ) (hn : 1 ≤ n) (h : (P n).2 = 2) :
    (n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1)) ∨ (n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2)) := by
  rw [P_snd n hn] at h
  by_contra hc
  push Not at hc
  have e1 : ¬ (n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1)) := fun h => (hc.1 h.1) h.2
  have e2 : ¬ (n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2)) := fun h => (hc.2 h.1) h.2
  rw [if_neg e1, if_neg e2] at h; omega

/-- The two `a`-sources never fire together (uses Lemma D). -/
theorem no_double_a (n : ℕ) (hn : 1 ≤ n) :
    ¬ ((n % 2 = 0 ∧ P (n / 2) = (1, 1)) ∧ (n % 3 = 0 ∧ P (n / 3) = (1, 2))) := by
  rintro ⟨⟨h2, h3t⟩, ⟨h3, h2t⟩⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 6 * t := ⟨n / 6, by omega⟩
  have ht1 : 1 ≤ t := by omega
  rw [show 6 * t / 2 = 3 * t by omega] at h3t
  rw [show 6 * t / 3 = 2 * t by omega] at h2t
  -- b = 2 at 2t forces 2t = 2 (mod 3)
  have hb : (P (2 * t)).2 = 2 := by rw [h2t]
  have ht3 : t % 3 = 1 := by
    rcases b_source (2 * t) (by omega) hb with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  -- a = 1 at 2t: P t ≠ (1,1)
  have hPt1 : P t ≠ (1, 1) := by
    intro h
    have ha : (P (2 * t)).1 = 1 := by rw [h2t]
    rw [P_fst (2 * t) (by omega), if_pos ⟨by omega, by rw [show 2 * t / 2 = t by omega]; exact h⟩] at ha
    omega
  have h3tI := (P11_iff (3 * t) (by omega)).1 h3t
  have hPt2 : P t ≠ (1, 2) := by
    intro h
    exact h3tI.2.1 ⟨by omega, by rw [show 3 * t / 3 = t by omega]; exact h⟩
  rcases a_source t ht1 hPt1 hPt2 with ⟨ht2, hu⟩ | ⟨h, -⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
    rw [show 2 * u / 2 = u by omega] at hu
    have hD := lemmaD u (by omega) hu
    exact h3tI.1 ⟨by omega, by rw [show 3 * (2 * u) / 2 = 3 * u by omega]; exact hD⟩
  · omega

/-- Theorem 1.5: every multiplicity in the universal run is at most 2. -/
theorem fst_le_two (n : ℕ) : (P n).1 ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [P]
  rw [P_fst n hn]
  have := no_double_a n hn
  split_ifs with h1 h2 <;> first | omega | exact absurd ⟨h1, h2⟩ this


/-! ## Cumulative counts and exact identities -/

/-- `cnt p x` = number of `k ∈ [1, x]` with `P k = p`. -/
def cnt (p : ℕ × ℕ) (x : ℕ) : ℕ := ((Finset.Icc 1 x).filter (fun k => P k = p)).card

theorem cnt_zero (p : ℕ × ℕ) : cnt p 0 = 0 := by simp [cnt]

theorem cnt_succ (p : ℕ × ℕ) (x : ℕ) : cnt p (x + 1) = cnt p x + if P (x + 1) = p then 1 else 0 := by
  unfold cnt
  rw [show Finset.Icc 1 (x + 1) = insert (x + 1) (Finset.Icc 1 x) by
    ext k; simp [Finset.mem_Icc]; omega]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- The four patterns are the only values. -/
theorem P_cases (n : ℕ) : P n = (1, 1) ∨ P n = (1, 2) ∨ P n = (2, 1) ∨ P n = (2, 2) := by
  have h1 := fst_pos n; have h2 := fst_le_two n; have h3 := snd_pos n; have h4 := snd_le_two n
  rcases hP : P n with ⟨a, b⟩
  rw [hP] at h1 h2 h3 h4; simp only at h1 h2 h3 h4
  interval_cases a <;> interval_cases b <;> simp

/-- [T]: the four counts add up to `x`. -/
theorem idT (x : ℕ) : cnt (1, 1) x + cnt (1, 2) x + cnt (2, 1) x + cnt (2, 2) x = x := by
  induction x with
  | zero => simp [cnt_zero]
  | succ x ih =>
    rw [cnt_succ, cnt_succ, cnt_succ, cnt_succ]
    rcases P_cases (x + 1) with h | h | h | h <;> simp [h] <;> omega

/-- `a = 2` at `n ≥ 1` iff exactly one `a`-source fires. -/
theorem fst_two_iff (n : ℕ) (hn : 1 ≤ n) : (P n).1 = 2 ↔
    (n % 2 = 0 ∧ P (n / 2) = (1, 1)) ∨ (n % 3 = 0 ∧ P (n / 3) = (1, 2)) := by
  rw [P_fst n hn]
  have := no_double_a n hn
  constructor
  · intro h; by_contra hc; push Not at hc
    rw [if_neg (fun h' => hc.1 h'.1 h'.2), if_neg (fun h' => hc.2 h'.1 h'.2)] at h; omega
  · rintro (h | h)
    · rw [if_pos h, if_neg (fun h' => this ⟨h, h'⟩)]
    · rw [if_neg (fun h' => this ⟨h', h⟩), if_pos h]

theorem snd_two_iff (n : ℕ) (hn : 1 ≤ n) : (P n).2 = 2 ↔
    (n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1)) ∨ (n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2)) := by
  rw [P_snd n hn]
  have nb : ¬ ((n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1)) ∧ (n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2))) := by
    rintro ⟨⟨h1, -⟩, ⟨h2, h22⟩⟩; have := residue22 _ h22; omega
  constructor
  · intro h; by_contra hc; push Not at hc
    rw [if_neg (fun h' => hc.1 h'.1 h'.2), if_neg (fun h' => hc.2 h'.1 h'.2)] at h; omega
  · rintro (h | h)
    · rw [if_pos h, if_neg (fun h' => nb ⟨h, h'⟩)]
    · rw [if_neg (fun h' => nb ⟨h', h⟩), if_pos h]

theorem cnt_div2_succ (p : ℕ × ℕ) (x : ℕ) :
    cnt p ((x + 1) / 2) = cnt p (x / 2) + if (x + 1) % 2 = 0 ∧ P ((x + 1) / 2) = p then 1 else 0 := by
  by_cases h : (x + 1) % 2 = 0
  · rw [show (x + 1) / 2 = x / 2 + 1 by omega, cnt_succ]
    by_cases hp : P (x / 2 + 1) = p <;> simp [hp, h]
  · rw [show (x + 1) / 2 = x / 2 by omega]; simp [h]

theorem cnt_div3_succ (p : ℕ × ℕ) (x : ℕ) :
    cnt p ((x + 1) / 3) = cnt p (x / 3) + if (x + 1) % 3 = 0 ∧ P ((x + 1) / 3) = p then 1 else 0 := by
  by_cases h : (x + 1) % 3 = 0
  · rw [show (x + 1) / 3 = x / 3 + 1 by omega, cnt_succ]
    by_cases hp : P (x / 3 + 1) = p <;> simp [hp, h]
  · rw [show (x + 1) / 3 = x / 3 by omega]; simp [h]

theorem cnt_div4_succ (p : ℕ × ℕ) (x : ℕ) :
    cnt p ((x + 1) / 4) = cnt p (x / 4) + if (x + 1) % 4 = 0 ∧ P ((x + 1) / 4) = p then 1 else 0 := by
  by_cases h : (x + 1) % 4 = 0
  · rw [show (x + 1) / 4 = x / 4 + 1 by omega, cnt_succ]
    by_cases hp : P (x / 4 + 1) = p <;> simp [hp, h]
  · rw [show (x + 1) / 4 = x / 4 by omega]; simp [h]

/-- [A]: `N21(x) + N22(x) = F(x/2) + N12(x/3)`. -/
theorem idA (x : ℕ) : cnt (2, 1) x + cnt (2, 2) x = cnt (1, 1) (x / 2) + cnt (1, 2) (x / 3) := by
  induction x with
  | zero => simp [cnt_zero]
  | succ x ih =>
    rw [cnt_succ, cnt_succ, cnt_div2_succ, cnt_div3_succ]
    have key := fst_two_iff (x + 1) (by omega)
    have nd := no_double_a (x + 1) (by omega)
    by_cases c2 : (x + 1) % 2 = 0 ∧ P ((x + 1) / 2) = (1, 1) <;>
    by_cases c3 : (x + 1) % 3 = 0 ∧ P ((x + 1) / 3) = (1, 2) <;>
    rcases P_cases (x + 1) with h | h | h | h <;>
    revert key nd <;> simp only [h, c2, c3, if_true, if_false, Prod.mk.injEq] <;> (try norm_num) <;> omega

theorem cnt_divS3_succ (p : ℕ × ℕ) (x : ℕ) :
    cnt p ((x + 1 + 1) / 3) = cnt p ((x + 1) / 3) + if (x + 1) % 3 = 2 ∧ P ((x + 1 + 1) / 3) = p then 1 else 0 := by
  by_cases h : (x + 1) % 3 = 2
  · rw [show (x + 1 + 1) / 3 = (x + 1) / 3 + 1 by omega, cnt_succ]
    by_cases hp : P ((x + 1) / 3 + 1) = p <;> simp [hp, h]
  · rw [show (x + 1 + 1) / 3 = (x + 1) / 3 by omega]; simp [h]

theorem cnt_divS4_succ (p : ℕ × ℕ) (x : ℕ) :
    cnt p ((x + 1 + 1) / 4) = cnt p ((x + 1) / 4) + if (x + 1) % 4 = 3 ∧ P ((x + 1 + 1) / 4) = p then 1 else 0 := by
  by_cases h : (x + 1) % 4 = 3
  · rw [show (x + 1 + 1) / 4 = (x + 1) / 4 + 1 by omega, cnt_succ]
    by_cases hp : P ((x + 1) / 4 + 1) = p <;> simp [hp, h]
  · rw [show (x + 1 + 1) / 4 = (x + 1) / 4 by omega]; simp [h]

/-- [B]: `N12(x) + N22(x) = N21((x+1)/3) + N22((x+1)/4)`. -/
theorem idB (x : ℕ) : cnt (1, 2) x + cnt (2, 2) x = cnt (2, 1) ((x + 1) / 3) + cnt (2, 2) ((x + 1) / 4) := by
  induction x with
  | zero => simp [cnt_zero]
  | succ x ih =>
    rw [cnt_succ, cnt_succ, cnt_divS3_succ, cnt_divS4_succ]
    have key := snd_two_iff (x + 1) (by omega)
    have r4 := residue22 ((x + 1 + 1) / 4)
    by_cases c3 : (x + 1) % 3 = 2 ∧ P ((x + 1 + 1) / 3) = (2, 1) <;>
    by_cases c4 : (x + 1) % 4 = 3 ∧ P ((x + 1 + 1) / 4) = (2, 2) <;>
    rcases P_cases (x + 1) with h | h | h | h <;>
    revert key r4 <;> simp only [h, c3, c4, if_true, if_false, Prod.mk.injEq] <;> (try norm_num) <;> omega

/-- Count of odd indices `k ≤ x` with `P k = p`. -/
def cnto (p : ℕ × ℕ) (x : ℕ) : ℕ := ((Finset.Icc 1 x).filter (fun k => k % 2 = 1 ∧ P k = p)).card

theorem cnto_zero (p : ℕ × ℕ) : cnto p 0 = 0 := by simp [cnto]

theorem cnto_succ (p : ℕ × ℕ) (x : ℕ) :
    cnto p (x + 1) = cnto p x + if (x + 1) % 2 = 1 ∧ P (x + 1) = p then 1 else 0 := by
  unfold cnto
  rw [show Finset.Icc 1 (x + 1) = insert (x + 1) (Finset.Icc 1 x) by
    ext k; simp [Finset.mem_Icc]; omega]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem cnto_div3_succ (p : ℕ × ℕ) (x : ℕ) :
    cnto p ((x + 1) / 3) = cnto p (x / 3) +
      if (x + 1) % 3 = 0 ∧ ((x + 1) / 3) % 2 = 1 ∧ P ((x + 1) / 3) = p then 1 else 0 := by
  by_cases h : (x + 1) % 3 = 0
  · rw [show (x + 1) / 3 = x / 3 + 1 by omega, cnto_succ]
    by_cases hp : (x / 3 + 1) % 2 = 1 ∧ P (x / 3 + 1) = p <;> simp [hp, h]
  · rw [show (x + 1) / 3 = x / 3 by omega]; simp [h]

/-- No `(2,2)` at odd indices. -/
theorem cnto22 (x : ℕ) : cnto (2, 2) x = 0 := by
  unfold cnto
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ ⟨hk, hp⟩
  have := residue22 k hp; omega

/-- [C3]: `N21odd(x) = N12odd(x/3)`. -/
theorem idC3 (x : ℕ) : cnto (2, 1) x = cnto (1, 2) (x / 3) := by
  induction x with
  | zero => simp [cnto_zero]
  | succ x ih =>
    rw [cnto_succ, cnto_div3_succ, ih]
    congr 1
    have key := fst_two_iff (x + 1) (by omega)
    have r22 := residue22 (x + 1)
    by_cases hodd : (x + 1) % 2 = 1
    · by_cases c3 : (x + 1) % 3 = 0 ∧ P ((x + 1) / 3) = (1, 2)
      · have h3odd : ((x + 1) / 3) % 2 = 1 := by omega
        have hf : (P (x + 1)).1 = 2 := key.2 (Or.inr c3)
        have hP : P (x + 1) = (2, 1) := by
          rcases P_cases (x + 1) with h | h | h | h <;> rw [h] at hf ⊢ <;> simp at hf ⊢
          exact absurd (r22 h) (by omega)
        simp [hodd, hP, c3, h3odd]
      · have hP : P (x + 1) ≠ (2, 1) := by
          intro hP
          have := key.1 (by rw [hP])
          rcases this with ⟨h2, -⟩ | h3
          · omega
          · exact c3 h3
        rw [if_neg (by tauto), if_neg (by tauto)]
    · rw [if_neg (by tauto), if_neg (by omega)]

theorem cnto_divS3_succ (p : ℕ × ℕ) (x : ℕ) :
    cnto p ((x + 1 + 1) / 3) = cnto p ((x + 1) / 3) +
      if (x + 1) % 3 = 2 ∧ ((x + 1 + 1) / 3) % 2 = 1 ∧ P ((x + 1 + 1) / 3) = p then 1 else 0 := by
  by_cases h : (x + 1) % 3 = 2
  · rw [show (x + 1 + 1) / 3 = (x + 1) / 3 + 1 by omega, cnto_succ]
    by_cases hp : ((x + 1) / 3 + 1) % 2 = 1 ∧ P ((x + 1) / 3 + 1) = p <;> simp [hp, h]
  · rw [show (x + 1 + 1) / 3 = (x + 1) / 3 by omega]; simp [h]

/-- Pointwise form of [C5]: an odd `b = 2` comes from an even `(2,1)` or from a `(2,2)`. -/
theorem C5_step (n : ℕ) (hn : 1 ≤ n) :
    (if n % 2 = 1 ∧ P n = (1, 2) then 1 else 0) +
      (if n % 3 = 2 ∧ ((n + 1) / 3) % 2 = 1 ∧ P ((n + 1) / 3) = (2, 1) then 1 else 0) =
    (if n % 3 = 2 ∧ P ((n + 1) / 3) = (2, 1) then 1 else 0) +
      (if n % 4 = 3 ∧ P ((n + 1) / 4) = (2, 2) then 1 else 0) := by
  have key := snd_two_iff n hn
  have r22 := residue22 n
  have r4 := residue22 ((n + 1) / 4)
  revert key r22 r4
  rcases P_cases n with h | h | h | h <;>
  by_cases hu : P ((n + 1) / 3) = (2, 1) <;> by_cases hv : P ((n + 1) / 4) = (2, 2) <;>
  simp [h, hu, hv] <;> (try split_ifs) <;> omega

/-- [C5]: `N12odd(x) + N21odd((x+1)/3) = N21((x+1)/3) + N22((x+1)/4)`. -/
theorem idC5 (x : ℕ) :
    cnto (1, 2) x + cnto (2, 1) ((x + 1) / 3) = cnt (2, 1) ((x + 1) / 3) + cnt (2, 2) ((x + 1) / 4) := by
  induction x with
  | zero => simp [cnto_zero, cnt_zero]
  | succ x ih =>
    rw [cnto_succ, cnto_divS3_succ, cnt_divS3_succ, cnt_divS4_succ]
    have := C5_step (x + 1) (by omega)
    omega

/-- [O]: every odd index carries one of the patterns `(1,1)`, `(1,2)`, `(2,1)`. -/
theorem idO (x : ℕ) : cnto (1, 1) x + cnto (1, 2) x + cnto (2, 1) x = (x + 1) / 2 := by
  induction x with
  | zero => simp [cnto_zero]
  | succ x ih =>
    rw [cnto_succ, cnto_succ, cnto_succ]
    have r22 := residue22 (x + 1)
    revert r22
    rcases P_cases (x + 1) with h | h | h | h <;> simp [h] <;> (try split_ifs) <;> omega

/-- [F-rec]: `F(x) = x − ⌊x/3⌋ − F(x/2) + F(x/3) + N22(x) + N22((x+1)/3) − N22((x+1)/4) + β`,
`β ∈ {−1, 0}`. -/
theorem F_rec (x : ℕ) :
    ((x : ℤ) - (x / 3 : ℕ) - cnt (1, 1) (x / 2) + cnt (1, 1) (x / 3) + cnt (2, 2) x
        + cnt (2, 2) ((x + 1) / 3) - cnt (2, 2) ((x + 1) / 4)) - 1 ≤ cnt (1, 1) x ∧
    (cnt (1, 1) x : ℤ) ≤ (x : ℤ) - (x / 3 : ℕ) - cnt (1, 1) (x / 2) + cnt (1, 1) (x / 3) + cnt (2, 2) x
        + cnt (2, 2) ((x + 1) / 3) - cnt (2, 2) ((x + 1) / 4) := by
  have t1 := idT x
  have t3 := idT (x / 3)
  have a := idA x
  have b := idB x
  by_cases h : (x + 1) % 3 = 0
  · have e : (x + 1) / 3 = x / 3 + 1 := by omega
    rw [e] at b ⊢
    have s1 := cnt_succ (2, 1) (x / 3)
    have s2 := cnt_succ (2, 2) (x / 3)
    have nd : ¬ (P (x / 3 + 1) = (2, 1) ∧ P (x / 3 + 1) = (2, 2)) := by
      rintro ⟨h1, h2⟩; rw [h1] at h2; simp at h2
    split_ifs at s1 s2 <;> (try tauto) <;> omega
  · have e : (x + 1) / 3 = x / 3 := by omega
    rw [e] at b ⊢
    omega

theorem P_eq_iff (n : ℕ) (p : ℕ × ℕ) : P n = p ↔ (P n).1 = p.1 ∧ (P n).2 = p.2 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2

/-- Lemma 3.1: `P k = (2,2)` iff `k = 9i − 1` with `i` odd, `P i = (1,2)` and `P ((9i−1)/2) = (1,1)`. -/
theorem P22_iff (k : ℕ) : P k = (2, 2) ↔
    ∃ i, k + 1 = 9 * i ∧ i % 2 = 1 ∧ P i = (1, 2) ∧ P (k / 2) = (1, 1) := by
  constructor
  · intro hk
    have r := residue22 k hk
    have hk1 : 1 ≤ k := by omega
    have fa := (fst_two_iff k hk1).1 (by rw [hk])
    have fb := (snd_two_iff k hk1).1 (by rw [hk])
    rcases fb with ⟨_, hj⟩ | ⟨h4, _⟩
    · rcases fa with ⟨_, h11⟩ | ⟨h3, _⟩
      · have hj1 : 1 ≤ (k + 1) / 3 := by omega
        have fj := (fst_two_iff ((k + 1) / 3) hj1).1 (by rw [hj])
        rcases fj with ⟨h2, _⟩ | ⟨_, h12⟩
        · omega
        · exact ⟨(k + 1) / 3 / 3, by omega, by omega, h12, h11⟩
      · omega
    · omega
  · rintro ⟨i, hi, hodd, h12, h11⟩
    have hk1 : 1 ≤ k := by omega
    have hj1 : 1 ≤ (k + 1) / 3 := by omega
    have fj : (P ((k + 1) / 3)).1 = 2 :=
      (fst_two_iff _ hj1).2 (Or.inr ⟨by omega, by rw [show (k + 1) / 3 / 3 = i by omega]; exact h12⟩)
    have hj : P ((k + 1) / 3) = (2, 1) := by
      have r := residue22 ((k + 1) / 3)
      rcases P_cases ((k + 1) / 3) with h | h | h | h <;> rw [h] at fj ⊢ <;> simp at fj ⊢
      exact absurd (r h) (by omega)
    rw [P_eq_iff]
    exact ⟨(fst_two_iff k hk1).2 (Or.inl ⟨by omega, h11⟩),
           (snd_two_iff k hk1).2 (Or.inl ⟨by omega, hj⟩)⟩

/-! ### Corollary 1.6: the six rules mod 6 -/

theorem rule0 (m : ℕ) (hm : 1 ≤ m) :
    P (6 * m) = if P (3 * m) = (1, 1) ∨ P (2 * m) = (1, 2) then (2, 1) else (1, 1) := by
  have nd := no_double_a (6 * m) (by omega)
  rw [show (6 * m) / 2 = 3 * m by omega, show (6 * m) / 3 = 2 * m by omega] at nd
  rw [P_eq _ (by omega), show (6 * m) / 2 = 3 * m by omega, show (6 * m) / 3 = 2 * m by omega]
  by_cases h1 : P (3 * m) = (1, 1) <;> by_cases h2 : P (2 * m) = (1, 2) <;>
    simp [h1, h2, show 6 * m % 2 = 0 by omega, show 6 * m % 3 = 0 by omega,
      show 6 * m % 4 ≠ 3 by omega] at nd ⊢

theorem rule1 (m : ℕ) :
    P (6 * m + 1) = if (6 * m + 1) % 24 = 7 ∧ P ((6 * m + 2) / 4) = (2, 2) then (1, 2) else (1, 1) := by
  rw [P_eq _ (by omega)]
  by_cases h : (6 * m + 1) % 24 = 7 ∧ P ((6 * m + 2) / 4) = (2, 2)
  · have r := residue22 _ h.2
    rw [if_pos h]
    simp [show (6 * m + 1) % 2 = 1 by omega, show (6 * m + 1) % 3 = 1 by omega,
      show (6 * m + 1) % 4 = 3 by omega, h.2]
  · rw [if_neg h]
    have : ¬ ((6 * m + 1) % 4 = 3 ∧ P ((6 * m + 1 + 1) / 4) = (2, 2)) := by
      rintro ⟨h4, h22⟩; have r := residue22 _ h22; exact h ⟨by omega, h22⟩
    simp [show (6 * m + 1) % 2 = 1 by omega, show (6 * m + 1) % 3 = 1 by omega]
    tauto

theorem rule2 (m : ℕ) :
    P (6 * m + 2) = (1 + (if P (3 * m + 1) = (1, 1) then 1 else 0),
                     1 + (if P (2 * m + 1) = (2, 1) then 1 else 0)) := by
  rw [P_eq _ (by omega), show (6 * m + 2) / 2 = 3 * m + 1 by omega,
    show (6 * m + 2 + 1) / 3 = 2 * m + 1 by omega]
  simp [show (6 * m + 2) % 2 = 0 by omega, show (6 * m + 2) % 3 = 2 by omega,
    show (6 * m + 2) % 4 ≠ 3 by omega]

theorem rule3 (m : ℕ) :
    P (6 * m + 3) = if P (2 * m + 1) = (1, 2) then (2, 1) else (1, 1) := by
  rw [P_eq _ (by omega), show (6 * m + 3) / 3 = 2 * m + 1 by omega]
  have : ¬ ((6 * m + 3) % 4 = 3 ∧ P ((6 * m + 3 + 1) / 4) = (2, 2)) := by
    rintro ⟨h4, h22⟩; have r := residue22 _ h22; omega
  by_cases h : P (2 * m + 1) = (1, 2) <;>
  simp [show (6 * m + 3) % 2 = 1 by omega, show (6 * m + 3) % 3 = 0 by omega, h] <;> tauto

theorem rule4 (m : ℕ) :
    P (6 * m + 4) = if P (3 * m + 2) = (1, 1) then (2, 1) else (1, 1) := by
  rw [P_eq _ (by omega), show (6 * m + 4) / 2 = 3 * m + 2 by omega]
  by_cases h : P (3 * m + 2) = (1, 1) <;>
  simp [show (6 * m + 4) % 2 = 0 by omega, show (6 * m + 4) % 3 = 1 by omega, h] <;>
    intro h4 <;> omega

theorem rule5 (m : ℕ) :
    P (6 * m + 5) = if P (2 * m + 2) = (2, 1) then (1, 2) else (1, 1) := by
  rw [P_eq _ (by omega), show (6 * m + 5 + 1) / 3 = 2 * m + 2 by omega]
  have : ¬ ((6 * m + 5) % 4 = 3 ∧ P ((6 * m + 5 + 1) / 4) = (2, 2)) := by
    rintro ⟨h4, h22⟩; have r := residue22 _ h22; omega
  by_cases h : P (2 * m + 2) = (2, 1) <;>
  simp [show (6 * m + 5) % 2 = 1 by omega, show (6 * m + 5) % 3 = 2 by omega, h] <;> tauto

/-- Odd indices carrying `(1,2)` lie in the classes `5, 11 (mod 12)` or `7 (mod 24)`. -/
theorem odd12_classes (i : ℕ) (hodd : i % 2 = 1) (h : P i = (1, 2)) :
    i % 12 = 5 ∨ i % 12 = 11 ∨ i % 24 = 7 := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 6 ∧ i = 6 * m + r := ⟨i / 6, i % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · omega
  · rw [rule1] at h; split_ifs at h with hc
    · omega
    · simp at h
  · omega
  · rw [rule3] at h; split_ifs at h <;> simp at h
  · omega
  · omega

/-! ### A kernel-evaluable table of `P`, packed 2 bits per index -/

def code (p : ℕ × ℕ) : ℕ := (p.1 - 1) * 2 + (p.2 - 1)

def get (T k : ℕ) : ℕ := T / 4 ^ k % 4

def stepT (T k : ℕ) : ℕ :=
  let a := 1 + (if k % 2 = 0 ∧ get T (k / 2) = 0 then 1 else 0)
             + (if k % 3 = 0 ∧ get T (k / 3) = 1 then 1 else 0)
  let b := 1 + (if k % 3 = 2 ∧ get T ((k + 1) / 3) = 2 then 1 else 0)
             + (if k % 4 = 3 ∧ get T ((k + 1) / 4) = 3 then 1 else 0)
  T + ((a - 1) * 2 + (b - 1)) * 4 ^ k

def build : ℕ → ℕ
  | 0 => 0
  | n + 1 => stepT (build n) (n + 1)

theorem get_add_low (T c j k : ℕ) (hjk : j < k) : get (T + c * 4 ^ k) j = get T j := by
  unfold get
  have e : c * 4 ^ k = (c * 4 ^ (k - j)) * 4 ^ j := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [e, Nat.add_mul_div_right _ _ (by positivity)]
  have : 4 ∣ c * 4 ^ (k - j) := Dvd.dvd.mul_left (dvd_pow_self 4 (by omega)) c
  omega

theorem get_add_top (T c k : ℕ) (hT : T < 4 ^ k) (hc : c < 4) : get (T + c * 4 ^ k) k = c := by
  unfold get
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hT]; omega

theorem code_lt (p : ℕ × ℕ) (hp : p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 2)) : code p < 4 := by
  rcases hp with rfl | rfl | rfl | rfl <;> simp [code]

theorem code_P_eq (j c : ℕ) (hc : c < 4) :
    code (P j) = c ↔ P j = ((c / 2) + 1, (c % 2) + 1) := by
  rcases P_cases j with h | h | h | h <;> rw [h] <;> simp [code] <;> omega

/-- The packed table is correct: `build n` stores `code (P k)` at every `k ≤ n`. -/
theorem build_spec (n : ℕ) : build n < 4 ^ (n + 1) ∧ ∀ k ≤ n, get (build n) k = code (P k) := by
  induction n with
  | zero => refine ⟨by simp [build], ?_⟩; intro k hk; interval_cases k; simp [build, get, code, P]
  | succ n ih =>
    obtain ⟨hlt, hget⟩ := ih
    have hT : build n < 4 ^ (n + 1) := hlt
    -- the value stored at `n+1`
    have key : ∀ j, j ≤ n → (get (build n) j = 0 ↔ P j = (1, 1)) ∧ (get (build n) j = 1 ↔ P j = (1, 2)) ∧
        (get (build n) j = 2 ↔ P j = (2, 1)) ∧ (get (build n) j = 3 ↔ P j = (2, 2)) := by
      intro j hj; rw [hget j hj]
      rcases P_cases j with h | h | h | h <;> rw [h] <;> simp [code]
    have hP := P_eq (n + 1) (by omega)
    have k2 := key ((n + 1) / 2) (by omega)
    have k3 := key ((n + 1) / 3) (by omega)
    have k3' := key ((n + 1 + 1) / 3) (by omega)
    have k4 := key ((n + 1 + 1) / 4) (by omega)
    have hcode : ((1 + (if (n + 1) % 2 = 0 ∧ get (build n) ((n + 1) / 2) = 0 then 1 else 0)
             + (if (n + 1) % 3 = 0 ∧ get (build n) ((n + 1) / 3) = 1 then 1 else 0)) - 1) * 2 +
          ((1 + (if (n + 1) % 3 = 2 ∧ get (build n) ((n + 1 + 1) / 3) = 2 then 1 else 0)
             + (if (n + 1) % 4 = 3 ∧ get (build n) ((n + 1 + 1) / 4) = 3 then 1 else 0)) - 1) = code (P (n + 1)) := by
      simp only [k2.1, k3.2.1, k3'.2.2.1, k4.2.2.2]
      rw [hP]
      simp only [code]
    have hc : code (P (n + 1)) < 4 := code_lt _ (P_cases _)
    have hb : build (n + 1) = build n + code (P (n + 1)) * 4 ^ (n + 1) := by
      simp only [build, stepT]; rw [hcode]
    refine ⟨?_, ?_⟩
    · rw [hb, pow_succ 4 (n + 1)]; nlinarith
    · intro k hk
      rw [hb]
      rcases Nat.lt_or_ge k (n + 1) with h | h
      · rw [get_add_low _ _ _ _ h]; exact hget k (by omega)
      · rw [show k = n + 1 by omega, get_add_top _ _ _ hT hc]

/-! ### The decomposition `N22 = (a) + (b) + (c)` -/

/-- Count of `s < n` satisfying `f`. -/
def cntf (f : ℕ → Prop) [DecidablePred f] (n : ℕ) : ℕ := ((Finset.range n).filter f).card

theorem cntf_zero (f : ℕ → Prop) [DecidablePred f] : cntf f 0 = 0 := by simp [cntf]

theorem cntf_succ (f : ℕ → Prop) [DecidablePred f] (n : ℕ) :
    cntf f (n + 1) = cntf f n + if f n then 1 else 0 := by
  unfold cntf
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

def fa (s : ℕ) : Prop := P (4 * s + 4) = (2, 1)
def fb (s : ℕ) : Prop := P (4 * s + 2) = (2, 1) ∧ P (27 * s + 11) ≠ (1, 1)
def fc (t : ℕ) : Prop := P (6 * t + 2) = (2, 2) ∧ P (108 * t + 31) = (1, 1)
instance : DecidablePred fa := fun s => by unfold fa; infer_instance
instance : DecidablePred fb := fun s => by unfold fb; infer_instance
instance : DecidablePred fc := fun s => by unfold fc; infer_instance

/-- The exceptional case of the class-`(a)` half index never happens. -/
theorem P_54_26 (t : ℕ) : P (54 * t + 26) ≠ (2, 2) := by
  intro h
  obtain ⟨i, hi, -, h12, -⟩ := (P22_iff _).1 h
  have : i = 6 * t + 3 := by omega
  subst this
  rw [show 6 * t + 3 = 6 * t + 3 from rfl, rule3] at h12
  split_ifs at h12 <;> simp at h12

/-- Pointwise form: which family a new `(2,2)` at `k = 9i − 1` belongs to. -/
theorem N22_point (k : ℕ) (hk : 1 ≤ k) :
    (if P k = (2, 2) then 1 else 0) =
      (if (k + 1) % 9 = 0 ∧ (k + 1) / 9 % 12 = 11 ∧ fa ((k + 1) / 9 / 12) then 1 else 0) +
      (if (k + 1) % 9 = 0 ∧ (k + 1) / 9 % 12 = 5 ∧ fb ((k + 1) / 9 / 12) then 1 else 0) +
      (if (k + 1) % 9 = 0 ∧ (k + 1) / 9 % 24 = 7 ∧ fc ((k + 1) / 9 / 24) then 1 else 0) := by
  by_cases h9 : (k + 1) % 9 = 0
  swap
  · have : P k ≠ (2, 2) := by
      intro h; obtain ⟨i, hi, -⟩ := (P22_iff k).1 h; omega
    simp [h9, this]
  obtain ⟨i, hi⟩ : ∃ i, k + 1 = 9 * i := ⟨(k + 1) / 9, by omega⟩
  have hidiv : (k + 1) / 9 = i := by omega
  rw [hidiv]
  have hiff : P k = (2, 2) ↔ i % 2 = 1 ∧ P i = (1, 2) ∧ P (k / 2) = (1, 1) := by
    rw [P22_iff]
    constructor
    · rintro ⟨j, hj, h1, h2, h3⟩; have : j = i := by omega
      subst this; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨i, hi, h1, h2, h3⟩
  -- split on the class of `i`
  by_cases ca : i % 12 = 11
  · obtain ⟨s, hs⟩ : ∃ s, i = 12 * s + 11 := ⟨i / 12, by omega⟩
    have e1 : P i = if P (4 * s + 4) = (2, 1) then (1, 2) else (1, 1) := by
      rw [hs, show 12 * s + 11 = 6 * (2 * s + 1) + 5 by ring, rule5]
      rw [show 2 * (2 * s + 1) + 2 = 4 * s + 4 by ring]
    have e2 : P (k / 2) = (1, 1) := by
      rw [show k / 2 = 6 * (9 * s + 8) + 1 by omega, rule1]
      rw [if_neg]
      rintro ⟨hm, h22⟩
      obtain ⟨t, ht⟩ : ∃ t, s = 4 * t + 1 := ⟨s / 4, by omega⟩
      rw [show (6 * (9 * s + 8) + 2) / 4 = 54 * t + 26 by omega] at h22
      exact P_54_26 t h22
    have hfa : fa s ↔ P k = (2, 2) := by
      rw [hiff, fa]
      constructor
      · intro hf; exact ⟨by omega, by rw [e1, if_pos hf], e2⟩
      · rintro ⟨-, h, -⟩; by_contra hf; rw [e1, if_neg hf] at h; simp at h
    have m1 : i / 12 = s := by omega
    have m3 : ¬ i % 12 = 5 := by omega
    have m4 : ¬ i % 24 = 7 := by omega
    rw [m1]
    by_cases hf : fa s
    · simp [hfa.1 hf, hf, h9, ca, m3, m4]
    · have hn : ¬ P k = (2, 2) := fun h => hf (hfa.2 h)
      simp [hn, hf, h9, ca, m3, m4]
  by_cases cb : i % 12 = 5
  · obtain ⟨s, hs⟩ : ∃ s, i = 12 * s + 5 := ⟨i / 12, by omega⟩
    have e1 : P i = if P (4 * s + 2) = (2, 1) then (1, 2) else (1, 1) := by
      rw [hs, show 12 * s + 5 = 6 * (2 * s) + 5 by ring, rule5]
      rw [show 2 * (2 * s) + 2 = 4 * s + 2 by ring]
    have e2 : P (k / 2) = if P (27 * s + 11) = (1, 1) then (2, 1) else (1, 1) := by
      rw [show k / 2 = 6 * (9 * s + 3) + 4 by omega, rule4]
      rw [show 3 * (9 * s + 3) + 2 = 27 * s + 11 by ring]
    have hfb : fb s ↔ P k = (2, 2) := by
      rw [hiff, fb]
      constructor
      · rintro ⟨hf, hg⟩; exact ⟨by omega, by rw [e1, if_pos hf], by rw [e2, if_neg hg]⟩
      · rintro ⟨-, h, h'⟩
        refine ⟨?_, ?_⟩
        · by_contra hf; rw [e1, if_neg hf] at h; simp at h
        · intro hg; rw [e2, if_pos hg] at h'; simp at h'
    have m1 : i / 12 = s := by omega
    have m2 : ¬ i % 12 = 11 := by omega
    have m4 : ¬ i % 24 = 7 := by omega
    rw [m1]
    by_cases hf : fb s
    · simp [hfb.1 hf, hf, h9, cb, m2, m4]
    · have hn : ¬ P k = (2, 2) := fun h => hf (hfb.2 h)
      simp [hn, hf, h9, cb, m2, m4]
  by_cases cc : i % 24 = 7
  · obtain ⟨t, ht⟩ : ∃ t, i = 24 * t + 7 := ⟨i / 24, by omega⟩
    have e1 : P i = if P (6 * t + 2) = (2, 2) then (1, 2) else (1, 1) := by
      rw [ht, show 24 * t + 7 = 6 * (4 * t + 1) + 1 by ring, rule1]
      rw [show (6 * (4 * t + 1) + 2) / 4 = 6 * t + 2 by omega]
      by_cases h : P (6 * t + 2) = (2, 2)
      · rw [if_pos ⟨by omega, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    have hk2 : k / 2 = 108 * t + 31 := by omega
    have hfc : fc t ↔ P k = (2, 2) := by
      rw [hiff, fc, hk2]
      constructor
      · rintro ⟨hf, hg⟩; exact ⟨by omega, by rw [e1, if_pos hf], hg⟩
      · rintro ⟨-, h, h'⟩
        refine ⟨?_, h'⟩
        by_contra hf; rw [e1, if_neg hf] at h; simp at h
    have m1 : i / 24 = t := by omega
    have m2 : ¬ i % 12 = 11 := by omega
    have m3 : ¬ i % 12 = 5 := by omega
    rw [m1]
    by_cases hf : fc t
    · simp [hfc.1 hf, hf, h9, cc, m2, m3]
    · have hn : ¬ P k = (2, 2) := fun h => hf (hfc.2 h)
      simp [hn, hf, h9, cc, m2, m3]
  · have : P k ≠ (2, 2) := by
      intro h
      obtain ⟨h1, h2, -⟩ := hiff.1 h
      rcases odd12_classes i h1 h2 with h | h | h <;> omega
    simp [this, ca, cb, cc]

theorem cntf_step (f : ℕ → Prop) [DecidablePred f] (g : ℕ → ℕ) (x : ℕ) (c : Prop) [Decidable c]
    (hc : g (x + 1) = if c then g x + 1 else g x) :
    cntf f (g (x + 1)) = cntf f (g x) + if c ∧ f (g x) then 1 else 0 := by
  rw [hc]; split_ifs with h1 h2 h2
  · rw [cntf_succ, if_pos h2.2]
  · rw [cntf_succ, if_neg (fun h => h2 ⟨h1, h⟩)]
  · exact absurd h2.1 h1
  · simp

/-- `N22(x) = (a) + (b) + (c)` with `I = ⌊(x+1)/9⌋` and family sizes `⌊(I+1)/12⌋`, `⌊(I+7)/12⌋`,
`⌊(I+17)/24⌋`. -/
theorem N22_decomp (x : ℕ) : cnt (2, 2) x =
    cntf fa (((x + 1) / 9 + 1) / 12) + cntf fb (((x + 1) / 9 + 7) / 12) +
      cntf fc (((x + 1) / 9 + 17) / 24) := by
  induction x with
  | zero => simp [cnt_zero, cntf_zero]
  | succ x ih =>
    rw [cnt_succ, ih, N22_point (x + 1) (by omega)]
    rw [cntf_step fa (fun x => ((x + 1) / 9 + 1) / 12) x ((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 12 = 11)
          (by (try dsimp only); split_ifs <;> omega),
        cntf_step fb (fun x => ((x + 1) / 9 + 7) / 12) x ((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 12 = 5)
          (by (try dsimp only); split_ifs <;> omega),
        cntf_step fc (fun x => ((x + 1) / 9 + 17) / 24) x ((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 24 = 7)
          (by (try dsimp only); split_ifs <;> omega)]
    try dsimp only
    have ea : (x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 12 = 11 → ((x + 1) / 9 + 1) / 12 = (x + 1 + 1) / 9 / 12 := by omega
    have eb : (x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 12 = 5 → ((x + 1) / 9 + 7) / 12 = (x + 1 + 1) / 9 / 12 := by omega
    have ec : (x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 24 = 7 → ((x + 1) / 9 + 17) / 24 = (x + 1 + 1) / 9 / 24 := by omega
    have ha : ((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 12 = 11 ∧ fa ((x + 1 + 1) / 9 / 12)) ↔
        (((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 12 = 11) ∧ fa (((x + 1) / 9 + 1) / 12)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by rw [ea ⟨h1, h2⟩]; exact h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by rw [← ea ⟨h1, h2⟩]; exact h3⟩
    have hb : ((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 12 = 5 ∧ fb ((x + 1 + 1) / 9 / 12)) ↔
        (((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 12 = 5) ∧ fb (((x + 1) / 9 + 7) / 12)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by rw [eb ⟨h1, h2⟩]; exact h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by rw [← eb ⟨h1, h2⟩]; exact h3⟩
    have hc : ((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 24 = 7 ∧ fc ((x + 1 + 1) / 9 / 24)) ↔
        (((x + 1 + 1) % 9 = 0 ∧ (x + 1 + 1) / 9 % 24 = 7) ∧ fc (((x + 1) / 9 + 17) / 24)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by rw [ec ⟨h1, h2⟩]; exact h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by rw [← ec ⟨h1, h2⟩]; exact h3⟩
    rw [if_congr ha rfl rfl, if_congr hb rfl rfl, if_congr hc rfl rfl]
    ring

/-! ### A sound forward decider for `P` on arithmetic progressions -/

def memB (S c : ℕ) : Bool := S.testBit c
def otherB (S c : ℕ) : Bool :=
  (c != 0 && memB S 0) || (c != 1 && memB S 1) || (c != 2 && memB S 2) || (c != 3 && memB S 3)

def wrap (f : ℕ → ℕ → ℕ) (A B : ℕ) : ℕ :=
  (List.range (12 / Nat.gcd A 12)).foldl (fun acc r => acc ||| f (A * (12 / Nat.gcd A 12)) (A * r + B)) 0

def resOf (a0 a1 b0 b1 : Bool) : ℕ :=
  (if a0 && b0 then 1 else 0) + (if a0 && b1 then 2 else 0) + (if a1 && b0 then 4 else 0) +
    (if a1 && b1 then 8 else 0)

def evN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 15
  | d + 1, A, B =>
    let c2 := wrap (evN d) (A / 2) (B / 2)
    let c3 := wrap (evN d) (A / 3) (B / 3)
    let c3' := wrap (evN d) (A / 3) ((B + 1) / 3)
    let c4 := wrap (evN d) (A / 4) ((B + 1) / 4)
    resOf ((B % 2 != 0 || otherB c2 0) && (B % 3 != 0 || otherB c3 1))
      ((B % 2 == 0 && memB c2 0) || (B % 3 == 0 && memB c3 1))
      ((B % 3 != 2 || otherB c3' 2) && (B % 4 != 3 || otherB c4 3))
      ((B % 3 == 2 && memB c3' 2) || (B % 4 == 3 && memB c4 3))

theorem otherB_of (S c c' : ℕ) (hm : memB S c' = true) (hne : c' ≠ c) (hc : c' < 4) :
    otherB S c = true := by
  interval_cases c' <;> simp_all [otherB] <;> omega

theorem foldl_lor_mem (g : ℕ → ℕ) (c : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    memB (l.foldl (fun acc r => acc ||| g r) acc) c = (memB acc c || l.any (fun r => memB (g r) c)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc; simp only [List.foldl_cons, List.any_cons]; rw [ih]
    simp only [memB, Nat.testBit_lor]; cases acc.testBit c <;> cases (g x).testBit c <;> simp

theorem resOf_bit (a0 a1 b0 b1 : Bool) (a b : ℕ) (ha : (a = 1 ∧ a0 = true) ∨ (a = 2 ∧ a1 = true))
    (hb : (b = 1 ∧ b0 = true) ∨ (b = 2 ∧ b1 = true)) :
    memB (resOf a0 a1 b0 b1) ((a - 1) * 2 + (b - 1)) = true := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    rcases ha with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hb with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    first | (exact absurd h1 (by decide)) | (exact absurd h2 (by decide)) | decide

/-- Soundness of `wrap`, given soundness of the inner evaluator on progressions with `12 ∣ A`. -/
theorem wrap_sound (f : ℕ → ℕ → ℕ)
    (hf : ∀ A B, 12 ∣ A → 1 ≤ A → 1 ≤ B → ∀ t, memB (f A B) (code (P (A * t + B))) = true)
    (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (t : ℕ) : memB (wrap f A B) (code (P (A * t + B))) = true := by
  unfold wrap
  set q := 12 / Nat.gcd A 12 with hq
  have hgpos : 0 < Nat.gcd A 12 := Nat.gcd_pos_of_pos_right _ (by norm_num)
  have hgd : Nat.gcd A 12 ∣ 12 := Nat.gcd_dvd_right _ _
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by norm_num) hgd) hgpos
  have h12 : 12 ∣ A * q := by
    obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left A 12
    have e : Nat.gcd A 12 * q = 12 := Nat.mul_div_cancel' hgd
    refine ⟨a', ?_⟩
    calc A * q = a' * (Nat.gcd A 12 * q) := by (conv_lhs => rw [ha']); ring
      _ = 12 * a' := by rw [e]; ring
  rw [foldl_lor_mem]
  simp only [memB, Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range]
  refine ⟨t % q, Nat.mod_lt _ hqpos, ?_⟩
  have e : A * t + B = A * q * (t / q) + (A * (t % q) + B) := by
    conv_lhs => rw [← Nat.div_add_mod t q]
    ring
  rw [e]
  exact hf _ _ h12 (Nat.one_le_iff_ne_zero.2 (by positivity)) (by omega) _

theorem code_P_lt (j : ℕ) : code (P j) < 4 := code_lt _ (P_cases j)

theorem code_P_eq_iff (j : ℕ) (p : ℕ × ℕ) (hp : p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 2)) :
    code (P j) = code p ↔ P j = p := by
  constructor
  · intro h; rcases P_cases j with h' | h' | h' | h' <;> rcases hp with rfl | rfl | rfl | rfl <;>
      rw [h'] at h ⊢ <;> simp_all [code]
  · rintro rfl; rfl

theorem src_on (S j : ℕ) (p : ℕ × ℕ) (hm : memB S (code (P j)) = true) (h : P j = p) :
    memB S (code p) = true := by rw [← h]; exact hm

theorem src_off (S j : ℕ) (p : ℕ × ℕ) (hp : p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 2))
    (hm : memB S (code (P j)) = true) (h : P j ≠ p) : otherB S (code p) = true :=
  otherB_of S (code p) (code (P j)) hm (fun e => h ((code_P_eq_iff j p hp).1 e)) (code_P_lt j)

theorem evN_sound : ∀ d A B, 12 ∣ A → 1 ≤ A → 1 ≤ B → ∀ t, memB (evN d A B) (code (P (A * t + B))) = true := by
  intro d
  induction d with
  | zero =>
    intro A B _ _ _ t
    have := code_P_lt (A * t + B)
    simp only [evN, memB]
    interval_cases h : code (P (A * t + B)) <;> decide
  | succ d ih =>
    intro A B h12 hA hB t
    have hw := wrap_sound (evN d) ih
    obtain ⟨a', rfl⟩ := h12
    have ha' : 1 ≤ a' := by omega
    set u := a' * t with hu
    have hk : 12 * a' * t + B = 12 * u + B := by rw [hu]; ring
    rw [hk]
    set k := 12 * u + B with hkdef
    have hk1 : 1 ≤ k := by omega
    have e6 : 6 * a' * t = 6 * u := by rw [hu]; ring
    have e4 : 4 * a' * t = 4 * u := by rw [hu]; ring
    have e3 : 3 * a' * t = 3 * u := by rw [hu]; ring
    have w2 : B % 2 = 0 → memB (wrap (evN d) (12 * a' / 2) (B / 2)) (code (P (k / 2))) = true := by
      intro h; have := hw (12 * a' / 2) (B / 2) (by omega) (by omega) t
      rw [show 12 * a' / 2 = 6 * a' by omega] at this ⊢; rw [e6, show 6 * u + B / 2 = k / 2 by omega] at this; exact this
    have w3 : B % 3 = 0 → memB (wrap (evN d) (12 * a' / 3) (B / 3)) (code (P (k / 3))) = true := by
      intro h; have := hw (12 * a' / 3) (B / 3) (by omega) (by omega) t
      rw [show 12 * a' / 3 = 4 * a' by omega] at this ⊢; rw [e4, show 4 * u + B / 3 = k / 3 by omega] at this; exact this
    have w3' : B % 3 = 2 → memB (wrap (evN d) (12 * a' / 3) ((B + 1) / 3)) (code (P ((k + 1) / 3))) = true := by
      intro h; have := hw (12 * a' / 3) ((B + 1) / 3) (by omega) (by omega) t
      rw [show 12 * a' / 3 = 4 * a' by omega] at this ⊢; rw [e4, show 4 * u + (B + 1) / 3 = (k + 1) / 3 by omega] at this; exact this
    have w4 : B % 4 = 3 → memB (wrap (evN d) (12 * a' / 4) ((B + 1) / 4)) (code (P ((k + 1) / 4))) = true := by
      intro h; have := hw (12 * a' / 4) ((B + 1) / 4) (by omega) (by omega) t
      rw [show 12 * a' / 4 = 3 * a' by omega] at this ⊢; rw [e3, show 3 * u + (B + 1) / 4 = (k + 1) / 4 by omega] at this; exact this
    have m2 : k % 2 = B % 2 := by omega
    have m3 : k % 3 = B % 3 := by omega
    have m4 : k % 4 = B % 4 := by omega
    have f1 := fst_pos k; have f2 := fst_le_two k; have g1 := snd_pos k; have g2 := snd_le_two k
    have fa := fst_two_iff k hk1
    have fb := snd_two_iff k hk1
    have pa := P_fst k hk1
    have pb := P_snd k hk1
    have c0 : code (1, 1) = 0 := rfl
    have c1 : code (1, 2) = 1 := rfl
    have c2 : code (2, 1) = 2 := rfl
    have c3 : code (2, 2) = 3 := rfl
    simp only [evN]
    show memB _ (((P k).1 - 1) * 2 + ((P k).2 - 1)) = true
    apply resOf_bit
    · rcases (show (P k).1 = 1 ∨ (P k).1 = 2 by omega) with h | h
      · left; refine ⟨h, ?_⟩
        have n2 : ¬ (k % 2 = 0 ∧ P (k / 2) = (1, 1)) := fun hc => by have := fa.2 (Or.inl hc); omega
        have n3 : ¬ (k % 3 = 0 ∧ P (k / 3) = (1, 2)) := fun hc => by have := fa.2 (Or.inr hc); omega
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
        refine ⟨?_, ?_⟩
        · by_cases hb : B % 2 = 0
          · right; rw [← c0]; exact src_off _ _ _ (by simp) (w2 hb) (fun e => n2 ⟨by omega, e⟩)
          · left; exact hb
        · by_cases hb : B % 3 = 0
          · right; rw [← c1]; exact src_off _ _ _ (by simp) (w3 hb) (fun e => n3 ⟨by omega, e⟩)
          · left; exact hb
      · right; refine ⟨h, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases fa.1 h with ⟨h2, e⟩ | ⟨h3, e⟩
        · left; exact ⟨by omega, by rw [← c0]; exact src_on _ _ _ (w2 (by omega)) e⟩
        · right; exact ⟨by omega, by rw [← c1]; exact src_on _ _ _ (w3 (by omega)) e⟩
    · rcases (show (P k).2 = 1 ∨ (P k).2 = 2 by omega) with h | h
      · left; refine ⟨h, ?_⟩
        have n3 : ¬ (k % 3 = 2 ∧ P ((k + 1) / 3) = (2, 1)) := fun hc => by have := fb.2 (Or.inl hc); omega
        have n4 : ¬ (k % 4 = 3 ∧ P ((k + 1) / 4) = (2, 2)) := fun hc => by have := fb.2 (Or.inr hc); omega
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
        refine ⟨?_, ?_⟩
        · by_cases hb : B % 3 = 2
          · right; rw [← c2]; exact src_off _ _ _ (by simp) (w3' hb) (fun e => n3 ⟨by omega, e⟩)
          · left; exact hb
        · by_cases hb : B % 4 = 3
          · right; rw [← c3]; exact src_off _ _ _ (by simp) (w4 hb) (fun e => n4 ⟨by omega, e⟩)
          · left; exact hb
      · right; refine ⟨h, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases fb.1 h with ⟨h3, e⟩ | ⟨h4, e⟩
        · left; exact ⟨by omega, by rw [← c2]; exact src_on _ _ _ (w3' (by omega)) e⟩
        · right; exact ⟨by omega, by rw [← c3]; exact src_on _ _ _ (w4 (by omega)) e⟩

def ev (d A B : ℕ) : ℕ := wrap (evN d) A B

theorem ev_sound (d A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (t : ℕ) :
    memB (ev d A B) (code (P (A * t + B))) = true :=
  wrap_sound (evN d) (evN_sound d) A B hA hB t

end A330288

-- ===== N22B =====
namespace A330288

theorem cnt_mono (p : ℕ × ℕ) {x y : ℕ} (h : x ≤ y) : cnt p x ≤ cnt p y := by
  induction y with
  | zero => rw [show x = 0 by omega]
  | succ y ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [cnt_succ]; have := ih (by omega); omega

theorem cntf_le_of_le (f : ℕ → Prop) [DecidablePred f] {m n : ℕ} (h : m ≤ n) : cntf f m ≤ cntf f n := by
  induction n with
  | zero => rw [show m = 0 by omega]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [cntf_succ]; have := ih (by omega); omega

/-- `(a) + N22(4n) + F^o(2n) ≥ F(2n)`: a `(1,1)` at `2j` forces `a = 2` at `4j`. -/
theorem a_lower (n : ℕ) : cnt (1, 1) (2 * n) ≤ cntf fa n + cnt (2, 2) (4 * n) + cnto (1, 1) (2 * n) := by
  induction n with
  | zero => simp [cnt_zero, cnto_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    rw [cnt_succ (1, 1) (2 * n + 1), cnt_succ (1, 1) (2 * n), cnto_succ (1, 1) (2 * n + 1),
      cnto_succ (1, 1) (2 * n), cntf_succ, cnt_succ (2, 2) (4 * n + 1 + 1 + 1), cnt_succ (2, 2) (4 * n + 1 + 1),
      cnt_succ (2, 2) (4 * n + 1), cnt_succ (2, 2) (4 * n)]
    have key : P (2 * n + 1 + 1) = (1, 1) → P (4 * n + 1 + 1 + 1 + 1) = (2, 1) ∨ P (4 * n + 1 + 1 + 1 + 1) = (2, 2) := by
      intro h
      have := (fst_two_iff (4 * n + 1 + 1 + 1 + 1) (by omega)).2
        (Or.inl ⟨by omega, by rw [show (4 * n + 1 + 1 + 1 + 1) / 2 = 2 * n + 1 + 1 by omega]; exact h⟩)
      rcases P_cases (4 * n + 1 + 1 + 1 + 1) with h' | h' | h' | h' <;> rw [h'] at this ⊢ <;> simp_all
    have o1 : (2 * n + 1) % 2 = 1 := by omega
    have o2 : ¬ (2 * n + 1 + 1) % 2 = 1 := by omega
    simp only [fa, o1, o2, true_and, false_and, if_false]
    by_cases h1 : P (2 * n + 1 + 1) = (1, 1)
    · rcases key h1 with h | h <;> simp [h1, h] <;> split_ifs <;> omega
    · simp only [h1, if_false]; split_ifs <;> omega

/-- `(a)(m) + (b)(n) + N21^o(4n) ≤ N21(4n)` for `m ≤ n`: both families are even `(2,1)` indices. -/
theorem ab_upper (m n : ℕ) (hmn : m ≤ n) : cntf fa m + cntf fb n + cnto (2, 1) (4 * n) ≤ cnt (2, 1) (4 * n) := by
  have hm := cntf_le_of_le fa hmn
  suffices h : cntf fa n + cntf fb n + cnto (2, 1) (4 * n) ≤ cnt (2, 1) (4 * n) by omega
  clear hm hmn
  induction n with
  | zero => simp [cnt_zero, cnto_zero, cntf_zero]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    rw [cntf_succ fa, cntf_succ fb, cnt_succ (2, 1) (4 * n + 1 + 1 + 1), cnt_succ (2, 1) (4 * n + 1 + 1),
      cnt_succ (2, 1) (4 * n + 1), cnt_succ (2, 1) (4 * n), cnto_succ (2, 1) (4 * n + 1 + 1 + 1),
      cnto_succ (2, 1) (4 * n + 1 + 1), cnto_succ (2, 1) (4 * n + 1), cnto_succ (2, 1) (4 * n)]
    have e1 : 4 * n + 1 + 1 + 1 + 1 = 4 * n + 4 := by ring
    have e2 : 4 * n + 1 + 1 = 4 * n + 2 := by ring
    simp only [fa, fb, e1, e2, show (4 * n + 4) % 2 = 0 by omega, show (4 * n + 2) % 2 = 0 by omega,
      show (4 * n + 1) % 2 = 1 by omega, show (4 * n + 1 + 1 + 1) % 2 = 1 by omega]
    simp only [show ¬ ((0 : ℕ) = 1) by decide, false_and, if_false, true_and]
    by_cases h1 : P (4 * n + 1) = (2, 1) <;> by_cases h2 : P (4 * n + 2) = (2, 1) <;>
      by_cases h3 : P (4 * n + 2 + 1) = (2, 1) <;> by_cases h4 : P (4 * n + 4) = (2, 1) <;>
      simp only [h1, h2, h3, h4, if_true, if_false, true_and, false_and] <;> (try split_ifs) <;> omega

/-- `(c)(n) ≤ N22(6n)`. -/
theorem c_upper (n : ℕ) : cntf fc n ≤ cnt (2, 2) (6 * n) := by
  induction n with
  | zero => simp [cntf_zero]
  | succ n ih =>
    rw [cntf_succ]
    have h1 := cnt_mono (2, 2) (show 6 * n ≤ 6 * n + 1 by omega)
    have h2 : cnt (2, 2) (6 * n + 2) = cnt (2, 2) (6 * n + 1) + if P (6 * n + 2) = (2, 2) then 1 else 0 :=
      cnt_succ (2, 2) (6 * n + 1)
    have h3 := cnt_mono (2, 2) (show 6 * n + 2 ≤ 6 * (n + 1) by omega)
    by_cases h : fc n
    · rw [if_pos h]; unfold fc at h; rw [if_pos h.1] at h2; omega
    · rw [if_neg h]; split_ifs at h2 <;> omega

end A330288

-- ===== CertData =====
/-! Certified residue classes mod 1296 for family (b): for each listed `r`, every `s ≡ r (mod 1296)`
satisfies `fb s`. Checked by the kernel with the sound decider `ev`. -/

namespace A330288

def certT0 : List (ℕ × ℕ × ℕ) := [(1, 3, 3), (5, 5, 2), (6, 4, 9), (9, 3, 4), (13, 3, 2), (17, 6, 3), (18, 2, 8), (21, 3, 2), (22, 4, 10), (23, 9, 6), (27, 4, 10), (33, 4, 3), (37, 3, 2), (39, 4, 6), (41, 7, 4), (45, 3, 2), (49, 3, 3), (50, 7, 8), (53, 7, 2), (54, 2, 9)]
def certT1 : List (ℕ × ℕ × ℕ) := [(55, 3, 6), (57, 3, 4), (58, 4, 11), (65, 10, 3), (66, 2, 8), (70, 10, 9), (71, 10, 6), (73, 3, 4), (75, 4, 10), (77, 5, 2), (81, 3, 3), (82, 5, 11), (85, 3, 2), (93, 3, 2), (103, 3, 6), (105, 8, 4), (109, 3, 2), (113, 6, 3), (114, 4, 8), (117, 3, 2)]
def certT2 : List (ℕ × ℕ × ℕ) := [(121, 3, 4), (125, 8, 2), (129, 3, 3), (130, 4, 10), (135, 4, 6), (141, 4, 2), (145, 3, 3), (149, 5, 2), (150, 4, 9), (153, 3, 4), (157, 3, 2), (161, 6, 3), (162, 2, 8), (165, 3, 2), (166, 4, 10), (167, 9, 6), (171, 4, 10), (177, 5, 3), (181, 3, 2), (183, 4, 6)]
def certT3 : List (ℕ × ℕ × ℕ) := [(189, 3, 2), (193, 3, 3), (198, 2, 9), (199, 3, 6), (201, 3, 4), (210, 2, 8), (215, 9, 6), (217, 3, 4), (219, 4, 10), (221, 5, 2), (225, 3, 3), (226, 5, 11), (229, 3, 2), (233, 6, 4), (237, 3, 2), (246, 2, 12), (247, 3, 6), (249, 4, 4), (253, 3, 2), (257, 6, 3)]
def certT4 : List (ℕ × ℕ × ℕ) := [(258, 4, 8), (261, 3, 2), (265, 3, 4), (269, 7, 2), (273, 3, 3), (274, 4, 10), (279, 4, 6), (285, 5, 2), (289, 3, 3), (293, 5, 2), (297, 3, 4), (301, 3, 2), (306, 2, 8), (309, 3, 2), (315, 4, 10), (325, 3, 2), (327, 4, 6), (329, 7, 4), (333, 3, 2), (337, 3, 3)]
def certT5 : List (ℕ × ℕ × ℕ) := [(338, 7, 8), (341, 7, 2), (342, 2, 9), (343, 3, 6), (345, 3, 4), (354, 2, 8), (357, 4, 2), (361, 3, 4), (363, 4, 10), (365, 5, 2), (369, 3, 3), (373, 3, 2), (377, 6, 4), (381, 3, 2), (391, 3, 6), (397, 3, 2), (401, 6, 3), (405, 3, 2), (409, 3, 4), (417, 3, 3)]
def certT6 : List (ℕ × ℕ × ℕ) := [(418, 4, 10), (423, 4, 6), (433, 3, 3), (437, 5, 2), (438, 4, 9), (441, 3, 4), (445, 3, 2), (449, 6, 3), (450, 2, 8), (453, 3, 2), (454, 4, 10), (455, 9, 6), (459, 4, 10), (465, 4, 3), (469, 3, 2), (471, 4, 6), (473, 7, 4), (477, 3, 2), (481, 3, 3), (482, 7, 8)]
def certT7 : List (ℕ × ℕ × ℕ) := [(485, 7, 2), (486, 2, 9), (487, 3, 6), (489, 3, 4), (490, 4, 11), (497, 10, 3), (498, 2, 8), (501, 5, 2), (502, 10, 9), (503, 10, 6), (505, 3, 4), (507, 4, 10), (509, 5, 2), (513, 3, 3), (514, 5, 11), (517, 3, 2), (525, 3, 2), (535, 3, 6), (541, 3, 2), (545, 6, 3)]
def certT8 : List (ℕ × ℕ × ℕ) := [(546, 4, 8), (549, 3, 2), (553, 3, 4), (561, 3, 3), (562, 4, 10), (567, 4, 6), (573, 4, 2), (577, 3, 3), (581, 5, 2), (582, 4, 9), (585, 3, 4), (589, 3, 2), (593, 6, 3), (594, 2, 8), (597, 3, 2), (598, 4, 10), (599, 9, 6), (603, 4, 10), (609, 5, 3), (613, 3, 2)]
def certT9 : List (ℕ × ℕ × ℕ) := [(615, 4, 6), (617, 9, 4), (621, 3, 2), (625, 3, 3), (630, 2, 9), (631, 3, 6), (633, 3, 4), (634, 4, 11), (641, 10, 3), (642, 2, 8), (646, 10, 9), (647, 9, 6), (649, 3, 4), (651, 4, 10), (653, 5, 2), (657, 3, 3), (658, 5, 11), (661, 3, 2), (663, 5, 6), (665, 6, 4)]
def certT10 : List (ℕ × ℕ × ℕ) := [(669, 3, 2), (678, 2, 12), (679, 3, 6), (681, 4, 4), (685, 3, 2), (689, 6, 3), (690, 4, 8), (693, 3, 2), (697, 3, 4), (701, 7, 2), (705, 3, 3), (706, 4, 10), (711, 4, 6), (721, 3, 3), (725, 5, 2), (729, 3, 4), (733, 3, 2), (738, 2, 8), (741, 3, 2), (747, 4, 10)]
def certT11 : List (ℕ × ℕ × ℕ) := [(757, 3, 2), (759, 4, 6), (761, 7, 4), (765, 3, 2), (769, 3, 3), (770, 7, 8), (773, 7, 2), (774, 2, 9), (775, 3, 6), (777, 3, 4), (786, 2, 8), (789, 4, 2), (793, 3, 4), (795, 4, 10), (797, 5, 2), (801, 3, 3), (805, 3, 2), (809, 6, 4), (813, 3, 2), (823, 3, 6)]
def certT12 : List (ℕ × ℕ × ℕ) := [(825, 5, 4), (829, 3, 2), (833, 6, 3), (837, 3, 2), (841, 3, 4), (849, 3, 3), (850, 4, 10), (855, 4, 6), (865, 3, 3), (869, 5, 2), (870, 4, 9), (873, 3, 4), (877, 3, 2), (881, 6, 3), (882, 2, 8), (885, 3, 2), (886, 4, 10), (887, 9, 6), (891, 4, 10), (897, 4, 3)]
def certT13 : List (ℕ × ℕ × ℕ) := [(901, 3, 2), (903, 4, 6), (905, 7, 4), (909, 3, 2), (913, 3, 3), (917, 7, 2), (918, 2, 9), (919, 3, 6), (921, 3, 4), (930, 2, 8), (933, 5, 2), (937, 3, 4), (939, 4, 10), (941, 5, 2), (945, 3, 3), (946, 5, 11), (949, 3, 2), (957, 3, 2), (967, 3, 6), (973, 3, 2)]
def certT14 : List (ℕ × ℕ × ℕ) := [(977, 6, 3), (978, 4, 8), (981, 3, 2), (985, 3, 4), (989, 8, 2), (993, 3, 3), (994, 4, 10), (999, 4, 6), (1005, 4, 2), (1009, 3, 3), (1013, 5, 2), (1014, 4, 9), (1017, 3, 4), (1021, 3, 2), (1025, 6, 3), (1026, 2, 8), (1029, 3, 2), (1030, 4, 10), (1031, 9, 6), (1035, 4, 10)]
def certT15 : List (ℕ × ℕ × ℕ) := [(1045, 3, 2), (1047, 4, 6), (1053, 3, 2), (1057, 3, 3), (1062, 2, 9), (1063, 3, 6), (1065, 3, 4), (1074, 2, 8), (1079, 9, 6), (1081, 3, 4), (1083, 4, 10), (1085, 5, 2), (1089, 3, 3), (1090, 5, 11), (1093, 3, 2), (1095, 5, 6), (1097, 6, 4), (1101, 3, 2), (1111, 3, 6), (1113, 4, 4)]
def certT16 : List (ℕ × ℕ × ℕ) := [(1117, 3, 2), (1121, 6, 3), (1122, 4, 8), (1125, 3, 2), (1129, 3, 4), (1133, 7, 2), (1137, 3, 3), (1138, 4, 10), (1143, 4, 6), (1149, 5, 2), (1153, 3, 3), (1157, 5, 2), (1158, 7, 9), (1161, 3, 4), (1165, 3, 2), (1170, 2, 8), (1173, 3, 2), (1174, 4, 12), (1175, 11, 6), (1179, 4, 10)]
def certT17 : List (ℕ × ℕ × ℕ) := [(1189, 3, 2), (1191, 4, 6), (1193, 7, 4), (1197, 3, 2), (1201, 3, 3), (1205, 7, 2), (1206, 2, 9), (1207, 3, 6), (1209, 3, 4), (1218, 2, 8), (1221, 4, 2), (1225, 3, 4), (1227, 4, 10), (1229, 5, 2), (1233, 3, 3), (1237, 3, 2), (1241, 6, 4), (1245, 3, 2), (1255, 3, 6), (1257, 5, 4)]
def certT18 : List (ℕ × ℕ × ℕ) := [(1261, 3, 2), (1265, 6, 3), (1269, 3, 2), (1273, 3, 4), (1281, 3, 3), (1282, 4, 10), (1287, 4, 6)]
def certT : List (ℕ × ℕ × ℕ) := certT0 ++ certT1 ++ certT2 ++ certT3 ++ certT4 ++ certT5 ++ certT6 ++ certT7 ++ certT8 ++ certT9 ++ certT10 ++ certT11 ++ certT12 ++ certT13 ++ certT14 ++ certT15 ++ certT16 ++ certT17 ++ certT18

def okA (d r : ℕ) : Bool := ev d (4 * 1296) (4 * r + 2) == 4
def okB (d r : ℕ) : Bool := !memB (ev d (27 * 1296) (27 * r + 11)) 0

theorem certT0_ok : certT0.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT1_ok : certT1.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT2_ok : certT2.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT3_ok : certT3.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT4_ok : certT4.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT5_ok : certT5.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT6_ok : certT6.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT7_ok : certT7.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT8_ok : certT8.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT9_ok : certT9.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT10_ok : certT10.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT11_ok : certT11.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT12_ok : certT12.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT13_ok : certT13.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT14_ok : certT14.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT15_ok : certT15.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT16_ok : certT16.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT17_ok : certT17.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel
theorem certT18_ok : certT18.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by decide +kernel

end A330288

-- ===== Cert =====
namespace A330288

theorem certT_ok : certT.all (fun x => okA x.2.1 x.1 && okB x.2.2 x.1) = true := by
  simp only [certT, List.all_append, certT0_ok, certT1_ok, certT2_ok, certT3_ok, certT4_ok, certT5_ok, certT6_ok, certT7_ok, certT8_ok, certT9_ok, certT10_ok, certT11_ok, certT12_ok, certT13_ok, certT14_ok, certT15_ok, certT16_ok, certT17_ok, certT18_ok, Bool.and_self]

def inT (r : ℕ) : Bool := certT.any (fun x => x.1 == r)

theorem classes_fb (s : ℕ) (h : inT (s % 1296) = true) : fb s := by
  obtain ⟨⟨r, da, db⟩, hmem, hr⟩ := List.any_eq_true.1 h
  simp only [beq_iff_eq] at hr
  have hok := List.all_eq_true.1 certT_ok _ hmem
  simp only [Bool.and_eq_true, okA, okB, beq_iff_eq, Bool.not_eq_true'] at hok
  obtain ⟨hA, hB⟩ := hok
  have sA := ev_sound da (4 * 1296) (4 * r + 2) (by norm_num) (by omega) (s / 1296)
  have sB := ev_sound db (27 * 1296) (27 * r + 11) (by norm_num) (by omega) (s / 1296)
  rw [show 4 * 1296 * (s / 1296) + (4 * r + 2) = 4 * s + 2 by omega] at sA
  rw [show 27 * 1296 * (s / 1296) + (27 * r + 11) = 27 * s + 11 by omega] at sB
  rw [hA] at sA
  refine ⟨?_, ?_⟩
  · have hc : code (P (4 * s + 2)) = code (2, 1) := by
      have := code_P_lt (4 * s + 2)
      simp only [memB] at sA
      interval_cases h : code (P (4 * s + 2)) <;> first | rfl | exact absurd sA (by decide)
    exact (code_P_eq_iff _ _ (by simp)).1 hc
  · intro h11
    rw [h11] at sB
    have : code ((1 : ℕ), (1 : ℕ)) = 0 := rfl
    rw [this, hB] at sB
    exact Bool.false_ne_true sB

def chkLoop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, r, c => (decide (367 * r ≤ 1296 * c + 1296)) && chkLoop f (r + 1) (c + if inT r then 1 else 0)

theorem chkLoop_ok : chkLoop 1297 0 0 = true := by decide +kernel

def gT (s : ℕ) : Prop := inT (s % 1296) = true
instance : DecidablePred gT := fun s => by unfold gT; infer_instance

theorem chkLoop_spec : ∀ f r c, r + f ≤ 1297 → chkLoop f r c = true → c = cntf gT r →
    ∀ r', r ≤ r' → r' < r + f → 367 * r' ≤ 1296 * cntf gT r' + 1296 := by
  intro f
  induction f with
  | zero => intro r c _ _ _ r' h1 h2; omega
  | succ f ih =>
    intro r c hf h hc r' h1 h2
    simp only [chkLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [← hc]; exact h.1
    · apply ih (r + 1) _ (by omega) h.2 _ r' (by omega) (by omega)
      rw [cntf_succ, hc]
      have : gT r ↔ inT r = true := by
        unfold gT; rw [Nat.mod_eq_of_lt (show r < 1296 by omega)]
      by_cases hg : inT r = true
      · rw [if_pos hg, if_pos (this.2 hg)]
      · rw [if_neg hg, if_neg (fun h => hg (this.1 h))]

def cntInT : ℕ → ℕ
  | 0 => 0
  | n + 1 => cntInT n + if inT n then 1 else 0

theorem cntInT_1296 : cntInT 1296 = 367 := by decide +kernel

theorem cntf_gT_eq (n : ℕ) (hn : n ≤ 1296) : cntf gT n = cntInT n := by
  induction n with
  | zero => simp [cntf_zero, cntInT]
  | succ n ih =>
    rw [cntf_succ, ih (by omega), cntInT]
    have : gT n ↔ inT n = true := by
      unfold gT; rw [Nat.mod_eq_of_lt (show n < 1296 by omega)]
    by_cases hg : inT n = true
    · rw [if_pos hg, if_pos (this.2 hg)]
    · rw [if_neg hg, if_neg (fun h => hg (this.1 h))]

theorem cntf_gT_shift (n : ℕ) : cntf gT (n + 1296) = cntf gT n + cntf gT 1296 := by
  induction n with
  | zero => simp [cntf_zero]
  | succ n ih =>
    rw [show n + 1 + 1296 = (n + 1296) + 1 by ring, cntf_succ gT (n + 1296), ih, cntf_succ gT n]
    have : gT (n + 1296) ↔ gT n := by unfold gT; rw [Nat.add_mod_right]
    by_cases hg : gT n
    · rw [if_pos (this.2 hg), if_pos hg]; ring
    · rw [if_neg (fun h => hg (this.1 h)), if_neg hg]; ring

theorem cntf_gT_lower (n : ℕ) : 367 * n ≤ 1296 * cntf gT n + 1296 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 1297 with h | h
    · exact chkLoop_spec 1297 0 0 (by norm_num) chkLoop_ok (by simp [cntf_zero]) n (by omega) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1296 := ⟨n - 1296, by omega⟩
      have := ih m (by omega)
      rw [cntf_gT_shift, cntf_gT_eq 1296 le_rfl, cntInT_1296]
      omega

theorem cntf_mono (f g : ℕ → Prop) [DecidablePred f] [DecidablePred g] (h : ∀ s, f s → g s) (n : ℕ) :
    cntf f n ≤ cntf g n := by
  unfold cntf
  exact Finset.card_le_card (fun s hs => by simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, h s hs.2⟩)

/-- Lower bound for family (b). -/
theorem fb_lower (n : ℕ) : 367 * n ≤ 1296 * cntf fb n + 1296 := by
  have := cntf_mono gT fb (fun s hs => classes_fb s hs) n
  have := cntf_gT_lower n
  omega

end A330288

-- ===== Base =====
/-! Base case of the band theorem, checked by the kernel on the packed table for `x ≤ 51000`.
Bands are in units of `10⁻⁶`. -/

namespace A330288

def LF : ℕ := 542453
def L21 : ℕ := 287072
def L12 : ℕ := 83293
def L12o : ℕ := 84893
def L22 : ℕ := 4854
def HF : ℕ := 616382
def H21 : ℕ := 340776
def H12 : ℕ := 113017
def H12o : ℕ := 107273
def H22 : ℕ := 12053

/-- All ten band inequalities at `y`, in integer form `L·y ≤ 10⁶·q + 2·10⁶`, `10⁶·q ≤ H·y + 2·10⁶`. -/
def bandsAt (y cF c21 c12 c12o c22 : ℕ) : Prop :=
  LF * y ≤ 1000000 * cF + 2000000 ∧ 1000000 * cF ≤ HF * y + 2000000 ∧
  L21 * y ≤ 1000000 * c21 + 2000000 ∧ 1000000 * c21 ≤ H21 * y + 2000000 ∧
  L12 * y ≤ 1000000 * c12 + 2000000 ∧ 1000000 * c12 ≤ H12 * y + 2000000 ∧
  L12o * y ≤ 1000000 * c12o + 2000000 ∧ 1000000 * c12o ≤ H12o * y + 2000000 ∧
  L22 * y ≤ 1000000 * c22 + 2000000 ∧ 1000000 * c22 ≤ H22 * y + 2000000

instance (y cF c21 c12 c12o c22 : ℕ) : Decidable (bandsAt y cF c21 c12 c12o c22) := by
  unfold bandsAt; infer_instance

/-- The code at `k` predicted by the recursion from earlier table entries. -/
def stepCode (T k : ℕ) : ℕ :=
  ((1 + (if k % 2 = 0 ∧ get T (k / 2) = 0 then 1 else 0)
       + (if k % 3 = 0 ∧ get T (k / 3) = 1 then 1 else 0)) - 1) * 2 +
  ((1 + (if k % 3 = 2 ∧ get T ((k + 1) / 3) = 2 then 1 else 0)
       + (if k % 4 = 3 ∧ get T ((k + 1) / 4) = 3 then 1 else 0)) - 1)

def chunkRun (T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, _, cF, c21, c12, c12o, c22 => some (cF, c21, c12, c12o, c22)
  | f + 1, x, cF, c21, c12, c12o, c22 =>
    let c := get T (x + 1)
    if c = stepCode T (x + 1) ∧
        bandsAt (x + 1) (cF + (if c = 0 then 1 else 0)) (c21 + (if c = 2 then 1 else 0))
          (c12 + (if c = 1 then 1 else 0)) (c12o + (if c = 1 ∧ (x + 1) % 2 = 1 then 1 else 0))
          (c22 + (if c = 3 then 1 else 0)) then
      chunkRun T f (x + 1) (cF + (if c = 0 then 1 else 0)) (c21 + (if c = 2 then 1 else 0))
          (c12 + (if c = 1 then 1 else 0)) (c12o + (if c = 1 ∧ (x + 1) % 2 = 1 then 1 else 0))
          (c22 + (if c = 3 then 1 else 0))
    else none

end A330288

-- ===== TableData =====
/-! The packed table of `P` up to 51000 as a literal, checked chunk by chunk: at every index the stored
code satisfies the recursion of `P`, and the ten band inequalities hold. -/

namespace A330288

def tbl : ℕ := 2446944873013138053370853203454108100161752432186403364003746563054192078100629544437918410213677132329679115236970280794474762792526371595019650855238181184834167898962323386610547152627478815971678402238872135033701414240092297790367973398340562420288321897412714685483073161512703241470634183285166889412215981705205363559331478825006065982812639469374569701015185384224872357875043497717184812341577765989432169587146896053462777820598476840280927551202077471316504022710306341427361375998986512610016136350873126745237763905337675574785858093863300294527605516282642645676359914861145546544410025422036637605152423678567108434037800097240788746131643668702137876268988690994232120369421253984873660069336843621955180142931659125421723665989951961476265766830211293182202783405202971779347852151808507182652230320364722754810818901172710506337283855138647344138089053576372982298977365381009966102639103286961203841852377980555466993575773694632619827705773384014821111605352960806422812106782691829260899049388897596370579080558176192719389894063348303861342429203740371561562430419104043935569407260321560660022055797387878533641870058415304510182903155442992000325614697120519611048720543447142115068932067628420210775538505561956709864307174724633962192331606708542635680924946825904994870124820302894716114435839872547902528895311835662121265790550541663954066107828584324067043405078196228316641900613577987058520531991069416361517370184242016106251590897860681579680042746633035558461728196744228259537061536732548381763570098926403987450072814295604721430776730875990982592439009955980941269518798161887190321286864374997078844473639415219838237581545672627663682492592507592474338712941301008971156371206345846084495848025281030145926862105067596225604954179545198014548013580384458659277697135529156324089475151485902706471991671343374220712911618451205429092856528157653838021960002881370129433860723247657178337053322605648869210979491498176282186655235929789538768220671204034125256258238104170965970882669547613165631027731299966268468574497157455210733659016501559709669153723501192523049211508481933853808243204303803474106570087853376159288170461647244670424345297812845515609242595795481375961870490890456755597593472448446330309326441502372645167717798294462956220251168471817421350125828251404907620790720875955780698828079740744583579057838828951282685361831231758116260532553937257283558021351566308606516591546776362008154042218413154228614485917199140608138572880284205185894535916562047939375101678557903654051587368208631447261151749666283172367328247475086285559714517888620679613788285455361443329601485525965044700821965259059354946153498106307549458074995949100262340269776716951944878375952065030366907652877072594896500252451098417334107987653284464470310803965170086671097086186391208201810197883436346522825854319862353320519157813606814438554311739887345324248650985030511888495910328598097559523618279792897944302107260014135733816495643901772889193276907587882038716633416827453969255211216989080339464403653479569070831230423347869478179974245053108810682017600466809831546632810148629886132299272587516500617174260372100409080075601881964155205966954114768813367666257664473840291729304503894116931786694186144140163458497330934141284404109080108547964055597454873743550262736871346437868973298924942895561719026716688927024003034740222729758421818644737757674258791999827132820966025469771238515320862066549694458451361901812938537711505991652565344394238582916269575068730399725291743458515828184492147150569523143667743405892078188548127735008499249477849315488559368972592415968851743673792955062252160276768557069950028367153605057251202342691316105982864017851395266506582360629727909083552699139079180739749568098556816332257756340038578088715986634512823542287370909567334356314748774007477601391902215846334520802998270802678383211090789133472636912684433065865509089170800384871099429627989904896766361542254168212403028011445717701076087970351288842560704006316524209081157584321043032226204436348052698361335481131532724297004882378123770977706762076879637568412271739052098291919044584309514070059325105785781764208592333706311688192776339540836644336913950049607996329893091463943126173014463261861670606379672060304578647330931994226172799227138723512924532527525901235111153189993024113215420324936242522772606700423787546928837149847873414440041416727338569024180676871900845751202126930855576657662353658428650073706485959104707026124219531145265018351943344288154706196627636600932119862732690802361183534517949264097009520776411381104753765482812761227292082525571619252712708511417516320820429992745210188172129719424199466481144510693428631247989600546293204116339240675155923740838127605095563345466378895969522125489700933126319376342181430737703109046453862789229480923125315853449411515099085567625391259554948080795647147840879056568704861245503977216250034709665501167032829644553642937326787216836034589523259299997379769524821858146508059145360365688093492113433568714615752984899283890263692877089549661752036837671023015167309081537157080144309577815841487124524170434954928922660471696682183959203678317895959567602141039854639170507931984049159983170726851563138700627714865809769798923545148476768349571095558363441308721578512501170180229189176208240393019320672670343699283617187034825996556794536141317127402801640287323866233544303497590376628700991066195283764132617837501771945285160728639803503560455463575672247853376645624486857827685223285015855254534874208423960277348125859691261743853005299141234025571276908626849418201631173880054304046231581544533894217054361045073233456391703785140986510372994838419706975056765988381497405705505884575504411607968311122463380984752150592474019000635890396285623831858305121440344658844891633975947737067889057618682975866493247378182690677742165320149856294616385392427715270350427410639895466587190610465340388280727806730457155612279638979663999252201571320359884518212417558006946354393444581193502018704433961199752677468718931572251144278057185893352686929796168249835619423404685327162526896334500166268468251750789402044097790712409147321636061551661283428419607929152135222651737931564989661718724627599704547152057958678917689509029170160939191721758775316402604371902957918067676193015952814420939502565828529187643262422734441446141344198547632581483706108615297833419319654430833183099257494176016647408746662244653690683136287999134901754012922243846175853921222471146167347199520763451759658017830948164978517101050945963595832070798973434051784264124876983964332609639960168168505329221741970862337466697763916898367588161426056814484604349206865187337922202124077361882466453707998916990515137766986311699508490136990797247878990995195605889281190683506017010841524599552592134532613893626477164595123562934467997479189991076439999167158182612103089223272143281562756793836464166580623355587512577348869964947471925186127525638012111069278080523772246896776158466246855094523498339887974228672037905401478271023233554007304026390708628189840674659907783604251258603949304518577919117023312230258970250218658938078784510554111018527684373302199675289359723570102767053680435077660721259343886754881781081764639734657368501358410061163676441659129833106052147680813412682031149175279438483306199992680887684502537877620462807143891512779643379028584331009058979817922768153311075315705548175074923739976542716994338318862118647826292027919858558717359893468591853961294040467615295221018447207449033078669913384430196223426533123267409253641193847887703836462174582445732530648892413028164215981295280720366402951417671652527700282187119295593120829287537765809355858544528693015068570025096617862618544575324771173363658418861601169807053763873877588527263091932537571057792959354191360180065623362596602386595673253414502814774096884655553286102579279872999676076453876398194898012093919077130586731992467997639991165439897243731375194770962904615096126662728755170398049041876944184231321441782011160691110919984153410978888489474399120842714353155626321015176725859273326607097819978700793271062459121017219319326998292869666833094891446674928958817797383088907668383009351333123353421712744073303780830771111311584254621225006579003096470528607476021474964619981414175747563284233413363747383301783889697458808160174865866513146414242723781345272264656370367028573660255240504737762000991036099658580801959051830172040291228482299007783486720514365549918636435480581203700704328503965667723217171309454024344235407135226549930979055344701124598483779064075276262929052801999374369126325071997913542758545802181638288008341895820051151809985670967715150913114095266993024153411415384560742058429495158110408620604008735315061567903850409887879258780653863087699346311009191719896664447702904856198115036211490000849461423228676733409603222668712820003531764768120544046813069865696485485303258998503440837470569763135592118392078274817403250763025269053513206230859503352938807147872646002929790579983922264434671466811128058366298594595557213364797806009292647619947815746852788889121885477166276629383111880271599070393177318959961018003570662187077647830111151474720604602527450262195419005337701586991316992874840891410187892324717468096869061293198623025967132403470154739033869875079399329006614710704136916864533331952449164886597917573406102904815866991874840474088410339308961796563358284754071380410994975841487400409879466801508986790083705178810743952550178186960755969392464041918455681592328890702424933155287213883720309888448322649054002414246058880923370856411994182226309394168055129041189473703245851293416940994475543023791133743646114212629104088277340730143990201006428788249041128628010729390701162804864804426362307381995794775464364648429587838718999746914717683146390831795287462127121043305235831394940832126423726100990868111096356812461614249498169504116182907330683307986832219826975126359978825715975910093239174266415006782716276484897890189922468330289436382216319503788610672711286572359212000759924314558712120478037777229235929286206121253970502368261856227005026673529658602447882702738606370392014268407988427875732989627949889005487150637419852744426436561006574054370813295080773300971395202829587564448678751159139084049479270958887589381396090703467403775294375325499751294152784133638657195528764627312536138363308412774265799592198167968900660093209721024738312662511346989805455743108640499463329830865928605354507654407338296889867393371684599390404634546453382628934051763813047760668845603042121725437799765439745359324516104812462362221110203781098786005181714612684095310542048139235319229752292508228948536318720109160856031887203764989747180100259679454667746540741985618691652731991873087175005101327662763887790726753775844076213796679272505045187293099617954981578578890591112005768630191130296830022703471514109734971173617374880623094555931239360264826254159986187078889587080099263251744139312924327164997061453240444208977225488488841187844588466798264337376531389544646872058542445597854136604393098107621428437272845160544808014092463092470030872070165160639871088552487937575243580889538536500509376107021330750693078308571037357334158273910928720697536816894201189705688133923839939273047284224446924263658719739467453111869601981277939368450077743631280194744442145326079037251345900636598028232790777289350714431253877831287395206629075074570527625471519103347421246766924200275796755273740310577850278795953526414690598766397040183993800874787572202747827915678505207477433056104613192142160649081422273441763389995570451214931460766391328698664001085468271041280162554997687705512907364734657359265477029101521273364850832156162570909441663602585812731653218765833083971061917632506279877567297214099421757081693236898356770536178191398823595059843118467219707922730755001130536579977016648299997890850337709504080437823071836125295843421071277789924125737716355375232730355626555190048159052014592350764041146525652036119778801706281757092905801859986873229197970903708394297229739159419589308633171591697400433368114943108009221071541508671755646498514486670602506483911796173987403701765834363577117854266385673727023537813612468113973180704282339632295025982127443423267075717522635574849117680330752818351543021766811020217895108707342355088371514763183715759717926448451650326117014843029561962248953230458744029206370507862144375963867834637621463528720472701225086073016595740068309213115549211350742501105682411267045707978509357378399487582000582337941422440015501203737197590275210090418128914251345991403281828810062165822106545998449391632246203654747884525133185871407537438650345839672699832712865798619191727422785823304745881711353963580990453225556709698423797461902182374014593193234093110935442158088834214525898089272107271550372053025602124385506885274933622421373846549023968538983852302989621261772652082321686033847814294416960154583483235785115349168713612718742590454302947295646775044934222174847371210423918492272637155228897075534668678287815382865583467916091175662627884160127924622844979411041003087163055781961706929646114192700060915010680811099377416154715454357678743899691333060057903407728151484356294328906206743385847337124239720531861095194138849320830390824879040622726648608715341849745189787422769351110986603591663034668475991780994263738457217802973349584083132022848102683161730133998334753362077444149595736757886834325544017803367092547215937122418527254249692572941122622750616101387700943690751312106827599167827740963704587690944643881542024914821436784623749037931166828348313906090779094906916320852497950233661672239430105117257892402684127716073479873170392265231248505043490437074099472863323783413964950047702293850986016791570949253718897737616786056494896654034066179335157961637507368745503760867216144630412668250272683719547584044167860722146009756407778362150936823203686123031028099651046469126693615446029125660617734113414044954808858424853715059441177415917807562422703419871457906190220448348083415282222748170680281420322789061450114626462287295787778927313437729510672462133591193004385930766150633732369154178388301402563617034299849990078241677826860167615925096723467235664173187633479376481512316631568038380264562638379108971264861013148606446928958276516345870226132322053808523944437875590774365844146951399853975459842258093553913425382321180652361928340754015658041029099865897169428768617086081544139298955155951427133800255078390940059596910686103898087071372223141797300540306143423350577781738180102988608199580437125789366923422317650342439760116482157452566988410986216589962504918243749607538441820439502463948478653409673000122762420032529301866275817256845924551176584676165095327177105929097897155666933674151490990754692681747708740200879710690635142747730263770670310561495362265207756127400866560406224652458152623083951937022181217053000352468702149852931958955632441613900215953477078179493538566916932805211165626456421642026580834979028773767878763550138071904625264638885510311455750416512342092615665059820947393117457106825090386893950345956811863960155923778172164587395668290953896399727713562201910766605893918164077386054584720214036863315406587957386310800995404896877530079747729863912823950243821940674560594697203739135334345630235812436032069363456862783072096125388434317607524663639400154362106009992244571431055216494215764143756323065220802269049663398287811509127926991982774552912305938414675193902320583384230908052626859939773380769704352995277686785125318667871290958968181319412763437916346888513323278207634470621623096311830344935768458825434110543855284567112187704461130395865684704483732678884553196840523568235527971308422833696001212148099139328581772242769627861821869738102517832781358752919327875210079939800801771837172394134646345748572592227392191590439560461209197145476958329302674167296960682120163125382715891099469339808247673145339987433386189289229698416021804285229324862332785159178191590675435082668270442854418124331901621794888234927631933301740640222467586648715936996109865498235465534592817790458282407596432367094018811530742124535247765430846646587854825371665103072460195219412373030584066270784368160506389984207320173628591210278242432459359601551716083108030907859270729490736841742868881692286283969077069464811713373559037909573616361543571476330171117390170979690010781919653019466344910195545716691517786413437762581789627195610779574829208852137536129862856376278290028190338163500447934657953396954126798982364879809588822242254101273257340767907349808656751998344663897943272101509716521528392182134553866953941833346834550273504920687618606908318467627450558478455228024231163514559928587301696191348316348793493572526288402955122561392998826116975162938868339681579307444376460313407424349289586400303031870854978724207240316500360626294727524095160103890811131940553157235179012594120370401174673510237698306599437335183925743269211030724766387923502712208321700664679771727802535864340724977033458728818155636858425944229972311841369186181601782093802422381841826615591089332185408191409312952734696607298044488544890522444108082379198902692183728764947730452559948871479679806664438569566553378090237054308784187766166299283386024688369013739157026586641408017771326394046545644558041432173195566563040026482156369148091705016164021768394288877108885394034012395262300525071524775413974727331393479658558243309766882446666726391684327291551151643238431909843106860608411988613504260485052613791917524610135212514648851042341324847403721195182218826615884680978922961896476549795905915519075405622177422998133419754017785774051651771185421275529237940536259037146284775162754101736530058955597345584140749353509968735271469174808881948195860225876004220948572657086595438036145990682180059512748876305752927435278867551143171469726154711534503107465811285858195481750821730999580622355043080236229040108341131853781374203341955424793546831444960776249564039922168955399112712972036229926788122765935770930664246145992002514003506064992942823172575633189118994341919848392534535880283213854862959037899124026871938471605390774919204439475606675665838584837781121305031594919666368639014945431914288936935246317189644875413943797590605157279943127609353896500929749051515930819062401320844404736564011265210580004083341361619956326744242704655877296237468925055673942035617111995443609879338757454571612404914625639952982004286403810524961533500714912352701180894447191476997006254446116115768944915631593361195339033224369917953203894990482269841946030789896744346863774326183725378851564701078463403598491467278881918113990638419637860706710513061070992670225445081968561420437048868964892762702208128742494263546914284493126425301939970588843863335930286578539690685027819564339224443417997625478318171343842627813129778291929251830944233334967846469686915773678409729537416023414389371678505488392502385797345615164630807536750917430756814568546157474564286494238126373815691445193455069943060041401909019180767636398907026992484123229894243620475537629998933195692860529375610944548800837990284402573690663695522515818232106826221552567537510652964512006769343989189356467601502089173934750215349583186812995222775763126356157677139118459713123290409180863216322707509099862899215928711164301497130022560053601205036508007329887456561342077884511516508469669942201529632440284756283746810691554672062347778026782749173189955435326933521087912298237371686559623198186971708318639660783956358677969894518359600853456302377493930435245954223984886409793517735509086326791503038723463437137597842434890197750883681955494797251574781952171614190980514942933069252324565714159417032201670776366807106356142446086248589203009342406434135094324952689662326743073251034724839964266483668078004305719484537669953045066269545018635678826200406956233711762017430709511026912338028211782423874371094322887889075053587725977240672289154947464003066156711075029678017183466040400197522955708930238824023547937601403494969138437829364909087266645285449274464162726783191551552581336790375398559459756275676704623857577866138150126381191175233643813271976489922849168530133399288366176278134516926307767834988344097011758902332960570523952151827335233187440158627509276807667532252899816582379413236643461658989764632095245627776584091904216530305582528864151405075183704590486729521401826556485104445973011476563961946861883192785770506267963726550769617338255229743639840395024956993173919368251631054829907607838575806643146470824514811190470469386376133912731857659878778237972582904283786656402253453337995430199625312457029120289574156985635602108533554228722021904023829984939596783709205318610242886303385997017494730683716128997564126666806729860070230324627973508039527195697722986503599367736155412359200275158406233745200296538307929708883954883825126459026015620223985710372778498853097851674436207198690106462115509613359228450618001682968379916871626564622512173366429919298596543553543520495184971830656205476218516687862929491706868501316796631081673815621541095773490559077568764603555872702489484121462376989124211221494560217175724800324029578673548057300692562256152402272879821453397299214235362101203011298932619770277181371863057659189266617170581850177834806705826805779627085571931752715675661930421037291232775098294966637610182869706546059532910895849251818663599390793161991232474606630015554963836630151963143780194821280163310774673596447666792592063039433462597108061281656672215326347768780591215454190210497920785078829397492981334052271197482440191658023080767595496005996239165633308917592741656635946105019997417602772851250025173287534067244247471065978741398407803208743144326167196541910732293894854453897253269193133359928100297393272691732061154809575158316889091874264607831399468369242265420261164026615520274920197543151425933180113482912894975550407490360670593354883773597485118789777344500528655622115089290103200657977114043519519326100201235063841181996934676560373921104357274744777103425199817230337922540523324299860276567917811842704478071891761857108863364271578552304591106024279271257207120267460461303965121590373456762927115964574766634763152836515195483401418503656277837578170208765419671229215750228264080070935375978436408918439668808050387841405261260849978142734239545070261029609888645096983374493832767772837332366096985333456274934133613150222666765469851966921082632140974447506171730031569793031106127284560934433883328561252334332629078294533889956931029864993875430444708689501561127232243312385292427855544623795991419066535278295804539818048492925771602280425388800188828095540286776571376498707001588705640600602480260255668670647955357796984293013590804817097850560562041102193621814971551877569023927049419821847136100052619698923780689070569580540787408765917492068643791850802686908457155371381801455295965801050899938548436549510671095804180466485537728886747800079725292583138851993309041122463493138374203851825642830220766280740658531836336011744397239777016546661612028466916768642844215113993352566365078818248253981434604331502994044613338831277149617658496715707642353703999891039284936194116382173776631554483982340187970551921651878415689609774507102722500993904684832380312561179220493326589226896742175900746201087109057750010647668201897329887128359760708025508551673470177216254142938022752702599250033001649628983098314357610840303267803023331815316105813213634513365314319118101828737397348933609619867694598813264238988493382413295551167511597604090279594697840548351908583398904623961674092364264320832471410403384383387011749901193162739004331685813777572449857039152217347722633729251545931946461576393928117753263186264504381194548783413624995812272892554476155696709243686022753979185684929617018495035248036834747446217408651048573553396018781655185739011133003644221631966638550899658221771076731340912839494865321613552622724697077629992830140375743269026951960316100005717650248176082749536781314390350879777125946566524977421913089818203691779133212244450496669610653072110712826094499497952859625059587594215594615885236885577567284326914927719997676884164292747789873615839110401874133610761981891730724298506935483516056940646379329625967150529243591021807184458662938948959595776974638845757267001863700502280044810638327253820530439862682330186321838647495825208434962818218607651834417441769029105679925260050116112596648178435790373454672684808471146308159041308436910213413546842702292403304470784869641758304930847998117447489431242716265227338062745310252306538097713935258227643089811044715341383249665294933815429980493172581914949368248739954377491882471999370953581760216962236652985653874209424266546216892403724408727504993789049850516430751230452662573550373967295306531867703153530392224610719326352155568370131698770527080387732973314862514557748446029246138135852121514593585092858508916095158456184663650913414644908717647342371439521165566507906666693805499994468372419848760278881744939088268215046081004523280654094182780655339071130382785761427330431574280327749205030352607123793951744874897975338895606453310604491098235930733717366037743073496279403495515342978253777597988395262340748000197924051785706240558647792760072497486787054641326920291130071164243870024585516666731837214390291202762560349263024020320878654564478503066214616351579935041371466438048750477650564610527366657967954205442822600698269711999643632670919763027532057629434471159239306373298606525982805425640096688858730652075282506884662815600221425122883080379463158912698656612440562704739284144397246486494211646179307214877325555687233842800582738611653910016603901486443961420863544541935293284337434875018393438005924309787809793611316009976605144527374544006326736501334402881128850056187644901057789933228531891391591368816359706050779430942939681502718212379966184242020187145956447546101256559916189497050108543588212621902687541203499269747175932057327251499798009189843187810474994706585867382447814412737446927146449713374406758627077141759897607766257226556418965282223038132743095821252485744008770224980340209406946161109581233289639211115076585888514366128889192135608798445343587817644476806215784540098464687141387548620818933988592922524320740082413091837696065689989018325327098229032342618279888988050420222810917704243240810381896587420499126733062053870928155500529325203653504739824851120209518510845931996928996998462489153155023924219301176697096162028367492735643948393388085937480518104071056743750447113442898516120501007362486947344083448339579152690054946120412609171825943403265743356973601430996352911616134153387272018456213267876249070593891135748385240342737769679299120573698661250401947177539055158944650258703661440702131521017585330749644690699306810162103182305014983535524436210673881105116636706311858313902501898588650520575396954382755094148993249321794540668500824697375468811042577476042048607406687909957802937537018555502877671725606179794238229217948524429738613020498278111280381831410381461088504177340669412178573348325874971072160483371228021688025876782859000697647308630212108837380249290918035209814647372210672237867011412133820011849999040817020150896643236560963975894898498007559007190889606803255148998172540788236372689008383490910206587954175305409639200579205353214020756074244367019088417342461453241971280790105415875453828652823382151499174790005004793160504154904532742955284189334419215597134267273711556655831823204020599948105470379876042978213568888950706417990469497001112236479716515555301785479040487629322733940287831279828870780572930176242627690946074938322967356581875562485231746525183575283722578111956204106581861860743017619487991590037072214720458979695982684019303923383412909977837017363039136108683242402992827896238853211759875557813438444055375530571881400860772568835827004023121880398775609145471530260941005916223699434608514348578749136642612384736792688966769723891861832530218357682754228849622895447337828588851884098101706261550725939210845582940820392462206887068050766180752329455513235935400102031182056489874645446776526209140936003706833903365724593137168676795114256496360394416336368063599186441264763895333052382712418097809735915787158549652198229602019964938006565018687625700781894289029983734014269737807748745617299493068801548041271673728180548464284229053605592304223667572799777120743388310406769769840259268206192829092660758958996566223295435347825142829819518512374755676690866057825580628575645934219230302133232643216003926708077693244240704872880496005342438811903371427917570125604276383603350462058230338329968199811881682699844782740972413538813626925783218058431086040416675641510708434368998715864507650230922957259702940358061717760946158768223382140440545112416326884988800930709545990880003862574424382507051259493283098342239823198402395371637684751769132477960114756157348452906011972349088675735460129559973181541795861919896469354053272994317885705717957755377915026532350625131806243015893273099283342187771249781399099502994388628152464203989068551030269505926889115903279188269478727355251975622770190115032212805009782662916156005831155867934725685174999428267271358343244893278671345375434904750572177859210340675382078726099382385595653087006830836781659865124492645998558006527510269501472362298130026773940431162678673742215410269955405609196492090061590070563976567643182964847164270484826905122795231586556055264673505212477836685025967943357170192772429811329349317285339651431225351010428177951230254025233389125775181160253924110095161473864304087268710953487899937446760551959906351347106600331961836115465813572481294178050618943673142505797210182239564120966272257360813190472338282705610298043561243648906907755573886831194319442119349803369649316718013760163354926173936262296153125759778578154595847048649129536182573113718664696285855540648495298557652509735048499370571237917176762996514397517129236558693171671654061385517903097642921049198121451999443822488825968211137951951144609821360471319258297870581541236819698918253277203089692549016179491243448023026608384389303643627232418285141154900809462019276080230802894118822638503371368101780686337937368280452884922176689435785288077407781215472599541417975101961258164685667677458461213060083082941919152274452889895527480175586842908899006231363128884591527765461322978818785631121821353669413505048520597763691011064674942724666524460105469649129480715294412193447164459586396538800929632974160041702762889923866535730715289947692638967110121991892350221665372109575357133094223343147693887716364697041558568315187433186336

theorem tchunk0 : chunkRun tbl 5000 0 0 0 0 0 0 = some (2903, 1572, 485, 474, 40) := by decide +kernel
theorem tchunk1 : chunkRun tbl 5000 5000 2903 1572 485 474 40 = some (5766, 3152, 997, 974, 85) := by decide +kernel
theorem tchunk2 : chunkRun tbl 5000 10000 5766 3152 997 974 85 = some (8646, 4751, 1478, 1447, 125) := by decide +kernel
theorem tchunk3 : chunkRun tbl 5000 15000 8646 4751 1478 1447 125 = some (11636, 6251, 1948, 1901, 165) := by decide +kernel
theorem tchunk4 : chunkRun tbl 5000 20000 11636 6251 1948 1901 165 = some (14550, 7794, 2439, 2380, 217) := by decide +kernel
theorem tchunk5 : chunkRun tbl 5000 25000 14550 7794 2439 2380 217 = some (17395, 9388, 2962, 2891, 255) := by decide +kernel
theorem tchunk6 : chunkRun tbl 5000 30000 17395 9388 2962 2891 255 = some (20115, 11087, 3500, 3420, 298) := by decide +kernel
theorem tchunk7 : chunkRun tbl 5000 35000 20115 11087 3500 3420 298 = some (23083, 12620, 3963, 3871, 334) := by decide +kernel
theorem tchunk8 : chunkRun tbl 5000 40000 23083 12620 3963 3871 334 = some (25873, 14280, 4473, 4373, 374) := by decide +kernel
theorem tchunk9 : chunkRun tbl 5000 45000 25873 14280 4473 4373 374 = some (28909, 15762, 4924, 4811, 405) := by decide +kernel
theorem tchunk10 : chunkRun tbl 1000 50000 28909 15762 4924 4811 405 = some (29561, 16029, 5001, 4887, 409) := by decide +kernel

end A330288

-- ===== Table =====
namespace A330288

theorem stepCode_correct (T k : ℕ) (hk : 1 ≤ k) (hT : ∀ j < k, get T j = code (P j)) :
    stepCode T k = code (P k) := by
  have key : ∀ j, j < k → (get T j = 0 ↔ P j = (1, 1)) ∧ (get T j = 1 ↔ P j = (1, 2)) ∧
      (get T j = 2 ↔ P j = (2, 1)) ∧ (get T j = 3 ↔ P j = (2, 2)) := by
    intro j hj; rw [hT j hj]
    rcases P_cases j with h | h | h | h <;> rw [h] <;> simp [code]
  have k2 := key (k / 2) (by omega)
  have k3 := key (k / 3) (by omega)
  have k3' := key ((k + 1) / 3) (by omega)
  have k4 := key ((k + 1) / 4) (by omega)
  unfold stepCode
  simp only [k2.1, k3.2.1, k3'.2.2.1, k4.2.2.2]
  rw [P_eq k hk]
  simp only [code]

theorem chunkRun_spec (T : ℕ) : ∀ f x cF c21 c12 c12o c22 r,
    chunkRun T f x cF c21 c12 c12o c22 = some r →
    (∀ j ≤ x, get T j = code (P j)) →
    cF = cnt (1, 1) x → c21 = cnt (2, 1) x → c12 = cnt (1, 2) x → c12o = cnto (1, 2) x →
    c22 = cnt (2, 2) x →
    (∀ j ≤ x + f, get T j = code (P j)) ∧
    r = (cnt (1, 1) (x + f), cnt (2, 1) (x + f), cnt (1, 2) (x + f), cnto (1, 2) (x + f), cnt (2, 2) (x + f)) ∧
    ∀ y, x < y → y ≤ x + f →
      bandsAt y (cnt (1, 1) y) (cnt (2, 1) y) (cnt (1, 2) y) (cnto (1, 2) y) (cnt (2, 2) y) := by
  intro f
  induction f with
  | zero =>
    intro x cF c21 c12 c12o c22 r h hT e1 e2 e3 e4 e5
    simp only [chunkRun, Option.some.injEq] at h
    subst e1 e2 e3 e4 e5
    exact ⟨hT, h.symm, fun y h1 h2 => by omega⟩
  | succ f ih =>
    intro x cF c21 c12 c12o c22 r h hT e1 e2 e3 e4 e5
    rw [chunkRun] at h
    try dsimp only at h
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    have hcx : get T (x + 1) = code (P (x + 1)) := by
      rw [hc.1]; exact stepCode_correct T (x + 1) (by omega) (fun j hj => hT j (by omega))
    have hT' : ∀ j ≤ x + 1, get T j = code (P j) := by
      intro j hj; rcases Nat.lt_or_ge j (x + 1) with h' | h'
      · exact hT j (by omega)
      · rw [show j = x + 1 by omega]; exact hcx
    have s1 := cnt_succ (1, 1) x; have s2 := cnt_succ (2, 1) x; have s3 := cnt_succ (1, 2) x
    have s4 := cnto_succ (1, 2) x; have s5 := cnt_succ (2, 2) x
    have q1 : cnt (1, 1) (x + 1) = cF + (if get T (x + 1) = 0 then 1 else 0) := by
      rw [s1, e1, hcx]; rcases P_cases (x + 1) with hp | hp | hp | hp <;> simp [hp, code]
    have q2 : cnt (2, 1) (x + 1) = c21 + (if get T (x + 1) = 2 then 1 else 0) := by
      rw [s2, e2, hcx]; rcases P_cases (x + 1) with hp | hp | hp | hp <;> simp [hp, code]
    have q3 : cnt (1, 2) (x + 1) = c12 + (if get T (x + 1) = 1 then 1 else 0) := by
      rw [s3, e3, hcx]; rcases P_cases (x + 1) with hp | hp | hp | hp <;> simp [hp, code]
    have q4 : cnto (1, 2) (x + 1) = c12o + (if get T (x + 1) = 1 ∧ (x + 1) % 2 = 1 then 1 else 0) := by
      rw [s4, e4, hcx]; rcases P_cases (x + 1) with hp | hp | hp | hp <;> simp [hp, code, and_comm]
    have q5 : cnt (2, 2) (x + 1) = c22 + (if get T (x + 1) = 3 then 1 else 0) := by
      rw [s5, e5, hcx]; rcases P_cases (x + 1) with hp | hp | hp | hp <;> simp [hp, code]
    obtain ⟨hA, hB, hC⟩ := ih (x + 1) _ _ _ _ _ r h hT' q1.symm q2.symm q3.symm q4.symm q5.symm
    refine ⟨fun j hj => hA j (by omega), by rw [hB]; ring_nf, ?_⟩
    intro y h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [q1, q2, q3, q4, q5]; exact hc.2
    · exact hC y hlt (by omega)

theorem tbl_zero : get tbl 0 = 0 := by decide +kernel

/-- Base case of the band theorem: all ten bands hold for `y ≤ 51000`. -/
theorem base_bands (y : ℕ) (hy : y ≤ 51000) :
    bandsAt y (cnt (1, 1) y) (cnt (2, 1) y) (cnt (1, 2) y) (cnto (1, 2) y) (cnt (2, 2) y) := by
  have g0 : ∀ j ≤ 0, get tbl j = code (P j) := by
    intro j hj; rw [show j = 0 by omega, tbl_zero]; simp [P, code]
  have e0 : (0 : ℕ) = cnt (1, 1) 0 ∧ (0 : ℕ) = cnt (2, 1) 0 ∧ (0 : ℕ) = cnt (1, 2) 0 ∧ (0 : ℕ) = cnto (1, 2) 0 ∧
      (0 : ℕ) = cnt (2, 2) 0 := by simp [cnt_zero, cnto_zero]
  obtain ⟨e01, e02, e03, e04, e05⟩ := e0
  have r0 := chunkRun_spec tbl 5000 0 0 0 0 0 0 _ tchunk0 g0 e01 e02 e03 e04 e05
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r0
  obtain ⟨g1, ⟨e11, e12, e13, e14, e15⟩, b0⟩ := r0
  have r1 := chunkRun_spec tbl 5000 5000 2903 1572 485 474 40 _ tchunk1 g1 e11 e12 e13 e14 e15
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r1
  obtain ⟨g2, ⟨e21, e22, e23, e24, e25⟩, b1⟩ := r1
  have r2 := chunkRun_spec tbl 5000 10000 5766 3152 997 974 85 _ tchunk2 g2 e21 e22 e23 e24 e25
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r2
  obtain ⟨g3, ⟨e31, e32, e33, e34, e35⟩, b2⟩ := r2
  have r3 := chunkRun_spec tbl 5000 15000 8646 4751 1478 1447 125 _ tchunk3 g3 e31 e32 e33 e34 e35
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r3
  obtain ⟨g4, ⟨e41, e42, e43, e44, e45⟩, b3⟩ := r3
  have r4 := chunkRun_spec tbl 5000 20000 11636 6251 1948 1901 165 _ tchunk4 g4 e41 e42 e43 e44 e45
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r4
  obtain ⟨g5, ⟨e51, e52, e53, e54, e55⟩, b4⟩ := r4
  have r5 := chunkRun_spec tbl 5000 25000 14550 7794 2439 2380 217 _ tchunk5 g5 e51 e52 e53 e54 e55
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r5
  obtain ⟨g6, ⟨e61, e62, e63, e64, e65⟩, b5⟩ := r5
  have r6 := chunkRun_spec tbl 5000 30000 17395 9388 2962 2891 255 _ tchunk6 g6 e61 e62 e63 e64 e65
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r6
  obtain ⟨g7, ⟨e71, e72, e73, e74, e75⟩, b6⟩ := r6
  have r7 := chunkRun_spec tbl 5000 35000 20115 11087 3500 3420 298 _ tchunk7 g7 e71 e72 e73 e74 e75
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r7
  obtain ⟨g8, ⟨e81, e82, e83, e84, e85⟩, b7⟩ := r7
  have r8 := chunkRun_spec tbl 5000 40000 23083 12620 3963 3871 334 _ tchunk8 g8 e81 e82 e83 e84 e85
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r8
  obtain ⟨g9, ⟨e91, e92, e93, e94, e95⟩, b8⟩ := r8
  have r9 := chunkRun_spec tbl 5000 45000 25873 14280 4473 4373 374 _ tchunk9 g9 e91 e92 e93 e94 e95
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r9
  obtain ⟨g10, ⟨e101, e102, e103, e104, e105⟩, b9⟩ := r9
  have r10 := chunkRun_spec tbl 1000 50000 28909 15762 4924 4811 405 _ tchunk10 g10 e101 e102 e103 e104 e105
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r10
  obtain ⟨g11, ⟨e111, e112, e113, e114, e115⟩, b10⟩ := r10
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [bandsAt, cnt_zero, cnto_zero]
  by_cases c0 : y ≤ 5000
  · exact b0 y (by omega) c0
  by_cases c1 : y ≤ 10000
  · exact b1 y (by omega) c1
  by_cases c2 : y ≤ 15000
  · exact b2 y (by omega) c2
  by_cases c3 : y ≤ 20000
  · exact b3 y (by omega) c3
  by_cases c4 : y ≤ 25000
  · exact b4 y (by omega) c4
  by_cases c5 : y ≤ 30000
  · exact b5 y (by omega) c5
  by_cases c6 : y ≤ 35000
  · exact b6 y (by omega) c6
  by_cases c7 : y ≤ 40000
  · exact b7 y (by omega) c7
  by_cases c8 : y ≤ 45000
  · exact b8 y (by omega) c8
  by_cases c9 : y ≤ 50000
  · exact b9 y (by omega) c9
  exact b10 y (by omega) (by omega)

/-- The literal table is correct up to 51000. -/
theorem tbl_correct : ∀ j ≤ 51000, get tbl j = code (P j) := by
  have g0 : ∀ j ≤ 0, get tbl j = code (P j) := by
    intro j hj; rw [show j = 0 by omega, tbl_zero]; simp [P, code]
  have e0 : (0 : ℕ) = cnt (1, 1) 0 ∧ (0 : ℕ) = cnt (2, 1) 0 ∧ (0 : ℕ) = cnt (1, 2) 0 ∧ (0 : ℕ) = cnto (1, 2) 0 ∧
      (0 : ℕ) = cnt (2, 2) 0 := by simp [cnt_zero, cnto_zero]
  obtain ⟨e01, e02, e03, e04, e05⟩ := e0
  have r0 := chunkRun_spec tbl 5000 0 0 0 0 0 0 _ tchunk0 g0 e01 e02 e03 e04 e05
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r0
  obtain ⟨g1, ⟨e11, e12, e13, e14, e15⟩, b0⟩ := r0
  have r1 := chunkRun_spec tbl 5000 5000 2903 1572 485 474 40 _ tchunk1 g1 e11 e12 e13 e14 e15
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r1
  obtain ⟨g2, ⟨e21, e22, e23, e24, e25⟩, b1⟩ := r1
  have r2 := chunkRun_spec tbl 5000 10000 5766 3152 997 974 85 _ tchunk2 g2 e21 e22 e23 e24 e25
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r2
  obtain ⟨g3, ⟨e31, e32, e33, e34, e35⟩, b2⟩ := r2
  have r3 := chunkRun_spec tbl 5000 15000 8646 4751 1478 1447 125 _ tchunk3 g3 e31 e32 e33 e34 e35
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r3
  obtain ⟨g4, ⟨e41, e42, e43, e44, e45⟩, b3⟩ := r3
  have r4 := chunkRun_spec tbl 5000 20000 11636 6251 1948 1901 165 _ tchunk4 g4 e41 e42 e43 e44 e45
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r4
  obtain ⟨g5, ⟨e51, e52, e53, e54, e55⟩, b4⟩ := r4
  have r5 := chunkRun_spec tbl 5000 25000 14550 7794 2439 2380 217 _ tchunk5 g5 e51 e52 e53 e54 e55
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r5
  obtain ⟨g6, ⟨e61, e62, e63, e64, e65⟩, b5⟩ := r5
  have r6 := chunkRun_spec tbl 5000 30000 17395 9388 2962 2891 255 _ tchunk6 g6 e61 e62 e63 e64 e65
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r6
  obtain ⟨g7, ⟨e71, e72, e73, e74, e75⟩, b6⟩ := r6
  have r7 := chunkRun_spec tbl 5000 35000 20115 11087 3500 3420 298 _ tchunk7 g7 e71 e72 e73 e74 e75
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r7
  obtain ⟨g8, ⟨e81, e82, e83, e84, e85⟩, b7⟩ := r7
  have r8 := chunkRun_spec tbl 5000 40000 23083 12620 3963 3871 334 _ tchunk8 g8 e81 e82 e83 e84 e85
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r8
  obtain ⟨g9, ⟨e91, e92, e93, e94, e95⟩, b8⟩ := r8
  have r9 := chunkRun_spec tbl 5000 45000 25873 14280 4473 4373 374 _ tchunk9 g9 e91 e92 e93 e94 e95
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r9
  obtain ⟨g10, ⟨e101, e102, e103, e104, e105⟩, b9⟩ := r9
  have r10 := chunkRun_spec tbl 1000 50000 28909 15762 4924 4811 405 _ tchunk10 g10 e101 e102 e103 e104 e105
  simp only [Prod.mk.injEq, Nat.reduceAdd] at r10
  obtain ⟨g11, ⟨e111, e112, e113, e114, e115⟩, b10⟩ := r10
  exact g11

end A330288

-- ===== Step =====
namespace A330288

/-- Bands at every smaller argument. -/
def IH (x : ℕ) : Prop :=
  ∀ y < x, bandsAt y (cnt (1, 1) y) (cnt (2, 1) y) (cnt (1, 2) y) (cnto (1, 2) y) (cnt (2, 2) y)

theorem step22u (x : ℕ) (hx : 51000 < x) (hI : IH x) : 1000000 * cnt (2, 2) x ≤ 12053 * x + 2000000 := by
  have hd := N22_decomp x
  have hab := ab_upper (((x + 1) / 9 + 1) / 12) (((x + 1) / 9 + 7) / 12) (by omega)
  have hc3 := idC3 (4 * (((x + 1) / 9 + 7) / 12))
  have hcu := c_upper (((x + 1) / 9 + 17) / 24)
  have b1 := hI (4 * (((x + 1) / 9 + 7) / 12)) (by omega)
  have b2 := hI (4 * (((x + 1) / 9 + 7) / 12) / 3) (by omega)
  have b3 := hI (6 * (((x + 1) / 9 + 17) / 24)) (by omega)
  simp only [bandsAt, LF, L21, L12, L12o, L22, HF, H21, H12, H12o, H22] at b1 b2 b3
  have f1 : 9 * ((x + 1) / 9) ≤ x + 1 := Nat.mul_div_le _ _
  have f2 : 12 * (((x + 1) / 9 + 7) / 12) ≤ (x + 1) / 9 + 7 := Nat.mul_div_le _ _
  have f3 : 24 * (((x + 1) / 9 + 17) / 24) ≤ (x + 1) / 9 + 17 := Nat.mul_div_le _ _
  have f4 : 4 * (((x + 1) / 9 + 7) / 12) ≤ 3 * (4 * (((x + 1) / 9 + 7) / 12) / 3) + 2 := by omega
  linarith [b1.2.2.2.1, b2.2.2.2.2.2.2.1, b3.2.2.2.2.2.2.2.2.2]

theorem step22l (x : ℕ) (hx : 51000 < x) (hI : IH x) : 4854 * x ≤ 1000000 * cnt (2, 2) x + 2000000 := by
  have hd := N22_decomp x
  have ha := a_lower (((x + 1) / 9 + 1) / 12)
  have hO := idO (2 * (((x + 1) / 9 + 1) / 12))
  have hc3 := idC3 (2 * (((x + 1) / 9 + 1) / 12))
  have hb := fb_lower (((x + 1) / 9 + 7) / 12)
  obtain ⟨F1, -, -, -, -, -, O1, -, -, -⟩ := hI (2 * (((x + 1) / 9 + 1) / 12)) (by omega)
  obtain ⟨-, -, -, -, -, -, O2, -, -, -⟩ := hI (2 * (((x + 1) / 9 + 1) / 12) / 3) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, D2⟩ := hI (4 * (((x + 1) / 9 + 1) / 12)) (by omega)
  simp only [LF, L21, L12, L12o, L22, HF, H21, H12, H12o, H22] at F1 O1 O2 D2
  have f1 : x + 1 < 9 * ((x + 1) / 9) + 9 := by omega
  have f2 : (x + 1) / 9 + 1 < 12 * (((x + 1) / 9 + 1) / 12) + 12 := by omega
  have f3 : (x + 1) / 9 + 7 < 12 * (((x + 1) / 9 + 7) / 12) + 12 := by omega
  have f4 : 2 * (((x + 1) / 9 + 1) / 12) < 3 * (2 * (((x + 1) / 9 + 1) / 12) / 3) + 3 := by omega
  have f5 : 2 * ((2 * (((x + 1) / 9 + 1) / 12) + 1) / 2) ≤ 2 * (((x + 1) / 9 + 1) / 12) + 1 := by omega
  linarith

theorem step12 (x : ℕ) (hx : 51000 < x) (hI : IH x)
    (hD1 : 4854 * x ≤ 1000000 * cnt (2, 2) x + 2000000) (hD2 : 1000000 * cnt (2, 2) x ≤ 12053 * x + 2000000) :
    83293 * x ≤ 1000000 * cnt (1, 2) x + 2000000 ∧ 1000000 * cnt (1, 2) x ≤ 113017 * x + 2000000 := by
  have hB := idB x
  obtain ⟨-, -, A1, A2, -, -, -, -, -, -⟩ := hI ((x + 1) / 3) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, D1, D2⟩ := hI ((x + 1) / 4) (by omega)
  simp only [LF, L21, L12, L12o, L22, HF, H21, H12, H12o, H22] at A1 A2 D1 D2
  have f1 : 3 * ((x + 1) / 3) ≤ x + 1 := Nat.mul_div_le _ _
  have f2 : x + 1 < 3 * ((x + 1) / 3) + 3 := by omega
  have f3 : 4 * ((x + 1) / 4) ≤ x + 1 := Nat.mul_div_le _ _
  have f4 : x + 1 < 4 * ((x + 1) / 4) + 4 := by omega
  constructor <;> linarith

theorem step21 (x : ℕ) (hx : 51000 < x) (hI : IH x)
    (hD1 : 4854 * x ≤ 1000000 * cnt (2, 2) x + 2000000) (hD2 : 1000000 * cnt (2, 2) x ≤ 12053 * x + 2000000) :
    287072 * x ≤ 1000000 * cnt (2, 1) x + 2000000 ∧ 1000000 * cnt (2, 1) x ≤ 340776 * x + 2000000 := by
  have hA := idA x
  have hB := idB (x / 3)
  obtain ⟨F1, F2, -, -, -, -, -, -, -, -⟩ := hI (x / 2) (by omega)
  obtain ⟨-, -, A1, A2, -, -, -, -, -, -⟩ := hI ((x / 3 + 1) / 3) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, D1, D2⟩ := hI ((x / 3 + 1) / 4) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, E1, E2⟩ := hI (x / 3) (by omega)
  simp only [LF, L21, L12, L12o, L22, HF, H21, H12, H12o, H22] at F1 F2 A1 A2 D1 D2 E1 E2
  have g1 : 2 * (x / 2) ≤ x := Nat.mul_div_le _ _
  have g2 : x < 2 * (x / 2) + 2 := by omega
  have g3 : 3 * (x / 3) ≤ x := Nat.mul_div_le _ _
  have g4 : x < 3 * (x / 3) + 3 := by omega
  have f1 : 3 * ((x / 3 + 1) / 3) ≤ x / 3 + 1 := Nat.mul_div_le _ _
  have f2 : x / 3 + 1 < 3 * ((x / 3 + 1) / 3) + 3 := by omega
  have f3 : 4 * ((x / 3 + 1) / 4) ≤ x / 3 + 1 := Nat.mul_div_le _ _
  have f4 : x / 3 + 1 < 4 * ((x / 3 + 1) / 4) + 4 := by omega
  constructor <;> linarith

theorem step12o (x : ℕ) (hx : 51000 < x) (hI : IH x) :
    84893 * x ≤ 1000000 * cnto (1, 2) x + 2000000 ∧ 1000000 * cnto (1, 2) x ≤ 107273 * x + 2000000 := by
  have h5 := idC5 x
  have h3 := idC3 ((x + 1) / 3)
  obtain ⟨-, -, A1, A2, -, -, -, -, -, -⟩ := hI ((x + 1) / 3) (by omega)
  obtain ⟨-, -, -, -, -, -, O1, O2, -, -⟩ := hI ((x + 1) / 3 / 3) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, D1, D2⟩ := hI ((x + 1) / 4) (by omega)
  simp only [LF, L21, L12, L12o, L22, HF, H21, H12, H12o, H22] at A1 A2 O1 O2 D1 D2
  have f1 : 3 * ((x + 1) / 3) ≤ x + 1 := Nat.mul_div_le _ _
  have f2 : x + 1 < 3 * ((x + 1) / 3) + 3 := by omega
  have f3 : 4 * ((x + 1) / 4) ≤ x + 1 := Nat.mul_div_le _ _
  have f4 : x + 1 < 4 * ((x + 1) / 4) + 4 := by omega
  have f5 : 3 * ((x + 1) / 3 / 3) ≤ (x + 1) / 3 := Nat.mul_div_le _ _
  have f6 : (x + 1) / 3 < 3 * ((x + 1) / 3 / 3) + 3 := by omega
  constructor <;> linarith

theorem stepF (x : ℕ) (hx : 51000 < x) (hI : IH x)
    (hD1 : 4854 * x ≤ 1000000 * cnt (2, 2) x + 2000000) (hD2 : 1000000 * cnt (2, 2) x ≤ 12053 * x + 2000000) :
    542453 * x ≤ 1000000 * cnt (1, 1) x + 2000000 ∧ 1000000 * cnt (1, 1) x ≤ 616382 * x + 2000000 := by
  have hR := F_rec x
  obtain ⟨F1, F2, -, -, -, -, -, -, -, -⟩ := hI (x / 2) (by omega)
  obtain ⟨G1, G2, -, -, -, -, -, -, -, -⟩ := hI (x / 3) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, D1, D2⟩ := hI ((x + 1) / 3) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, E1, E2⟩ := hI ((x + 1) / 4) (by omega)
  simp only [LF, L21, L12, L12o, L22, HF, H21, H12, H12o, H22] at F1 F2 G1 G2 D1 D2 E1 E2
  have g1 : 2 * (x / 2) ≤ x := Nat.mul_div_le _ _
  have g2 : x < 2 * (x / 2) + 2 := by omega
  have g3 : 3 * (x / 3) ≤ x := Nat.mul_div_le _ _
  have g4 : x < 3 * (x / 3) + 3 := by omega
  have f1 : 3 * ((x + 1) / 3) ≤ x + 1 := Nat.mul_div_le _ _
  have f2 : x + 1 < 3 * ((x + 1) / 3) + 3 := by omega
  have f3 : 4 * ((x + 1) / 4) ≤ x + 1 := Nat.mul_div_le _ _
  have f4 : x + 1 < 4 * ((x + 1) / 4) + 4 := by omega
  zify at *
  constructor <;> linarith

/-- **Band theorem.** All ten bands hold for every `x`. -/
theorem bands_all (x : ℕ) :
    bandsAt x (cnt (1, 1) x) (cnt (2, 1) x) (cnt (1, 2) x) (cnto (1, 2) x) (cnt (2, 2) x) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases le_or_gt x 51000 with hx | hx
    · exact base_bands x hx
    have hI : IH x := ih
    have d2 := step22u x hx hI
    have d1 := step22l x hx hI
    obtain ⟨b1, b2⟩ := step12 x hx hI d1 d2
    obtain ⟨a1, a2⟩ := step21 x hx hI d1 d2
    obtain ⟨o1, o2⟩ := step12o x hx hI
    obtain ⟨f1, f2⟩ := stepF x hx hI d1 d2
    exact ⟨f1, f2, a1, a2, b1, b2, o1, o2, d1, d2⟩

end A330288

-- ===== IM =====
namespace A330288

/-- `I(M)`: pool ≥ evens + 2, written with the counts of the universal run:
pool = `F(M) − F((2M+1)/4) + N12((4M+2)/6) − N12((2M+1)/6)`,
evens = `N21(M) − N21((2M+2)/6) + N22(M) − N22((2M+2)/8)`. -/
def IM (M : ℕ) : Prop :=
  cnt (2, 1) M + cnt (2, 2) M + 2 + cnt (1, 1) ((2 * M + 1) / 4) + cnt (1, 2) ((2 * M + 1) / 6) ≤
    cnt (1, 1) M + cnt (1, 2) ((4 * M + 2) / 6) + cnt (2, 1) ((2 * M + 2) / 6) + cnt (2, 2) ((2 * M + 2) / 8)

theorem IM_large (M : ℕ) (hM : 8857 ≤ M) : IM M := by
  unfold IM
  have e1 : (2 * M + 1) / 4 = M / 2 := by omega
  have e2 : (2 * M + 1) / 6 = M / 3 := by omega
  have e3 : (4 * M + 2) / 6 = (2 * M + 1) / 3 := by omega
  have e4 : (2 * M + 2) / 6 = (M + 1) / 3 := by omega
  have e5 : (2 * M + 2) / 8 = (M + 1) / 4 := by omega
  rw [e1, e2, e3, e4, e5]
  have hA := idA M
  have hA' := idA ((M + 1) / 3)
  obtain ⟨F1, -, -, -, -, -, -, -, -, -⟩ := bands_all M
  obtain ⟨-, F2, -, -, -, -, -, -, -, -⟩ := bands_all (M / 2)
  obtain ⟨F3, -, -, -, -, -, -, -, -, -⟩ := bands_all ((M + 1) / 3 / 2)
  obtain ⟨-, -, -, -, B1, -, -, -, -, -⟩ := bands_all ((2 * M + 1) / 3)
  obtain ⟨-, -, -, -, -, B2, -, -, -, -⟩ := bands_all (M / 3)
  obtain ⟨-, -, -, -, B3, -, -, -, -, -⟩ := bands_all ((M + 1) / 3 / 3)
  obtain ⟨-, -, -, -, -, -, -, -, -, D1⟩ := bands_all ((M + 1) / 3)
  obtain ⟨-, -, -, -, -, -, -, -, D2, -⟩ := bands_all ((M + 1) / 4)
  simp only [LF, L21, L12, L12o, L22, HF, H21, H12, H12o, H22] at F1 F2 F3 B1 B2 B3 D1 D2
  have g1 : 2 * (M / 2) ≤ M := Nat.mul_div_le _ _
  have g2 : 3 * (M / 3) ≤ M := Nat.mul_div_le _ _
  have g3 : M + 1 < 3 * ((M + 1) / 3) + 3 := by omega
  have g3' : 3 * ((M + 1) / 3) ≤ M + 1 := Nat.mul_div_le _ _
  have g4 : (M + 1) / 3 < 2 * ((M + 1) / 3 / 2) + 2 := by omega
  have g5 : (M + 1) / 3 < 3 * ((M + 1) / 3 / 3) + 3 := by omega
  have g6 : 2 * M + 1 < 3 * ((2 * M + 1) / 3) + 3 := by omega
  have g7 : M + 1 < 4 * ((M + 1) / 4) + 4 := by omega
  linarith

end A330288

-- ===== IMData =====
/-! `I(M)` for `75 ≤ M ≤ 8857`, by a kernel-checked pointer loop over the literal table. -/

namespace A330288

def adv (T old new c k : ℕ) : ℕ := c + (if new = old + 1 ∧ get T new = k then 1 else 0)

def imLoop (T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, c1, c2, c3, c4, c5, c6, c7, c8 => some [c1, c2, c3, c4, c5, c6, c7, c8]
  | f + 1, M, c1, c2, c3, c4, c5, c6, c7, c8 =>
    if M + 1 < 33 ∨ M + 1 = 74 ∨ adv T M (M + 1) c5 2 + adv T M (M + 1) c7 3 + 2 + adv T ((2 * M + 1) / 4) ((2 * (M + 1) + 1) / 4) c2 0 +
        adv T ((2 * M + 1) / 6) ((2 * (M + 1) + 1) / 6) c3 1 ≤
        adv T M (M + 1) c1 0 + adv T ((4 * M + 2) / 6) ((4 * (M + 1) + 2) / 6) c4 1 +
        adv T ((2 * M + 2) / 6) ((2 * (M + 1) + 2) / 6) c6 2 + adv T ((2 * M + 2) / 8) ((2 * (M + 1) + 2) / 8) c8 3 then
      imLoop T f (M + 1) (adv T M (M + 1) c1 0) (adv T ((2 * M + 1) / 4) ((2 * (M + 1) + 1) / 4) c2 0)
        (adv T ((2 * M + 1) / 6) ((2 * (M + 1) + 1) / 6) c3 1) (adv T ((4 * M + 2) / 6) ((4 * (M + 1) + 2) / 6) c4 1)
        (adv T M (M + 1) c5 2) (adv T ((2 * M + 2) / 6) ((2 * (M + 1) + 2) / 6) c6 2)
        (adv T M (M + 1) c7 3) (adv T ((2 * M + 2) / 8) ((2 * (M + 1) + 2) / 8) c8 3)
    else none

theorem imchunk0 : imLoop tbl 1500 0 0 0 0 0 0 0 0 0 = some [876, 432, 47, 103, 468, 153, 11, 3] := by decide +kernel
theorem imchunk1 : imLoop tbl 1500 1500 876 432 47 103 468 153 11 3 = some [1717, 876, 103, 191, 953, 323, 26, 7] := by decide +kernel
theorem imchunk2 : imLoop tbl 1500 3000 1717 876 103 191 953 323 26 7 = some [2604, 1308, 145, 304, 1418, 468, 35, 10] := by decide +kernel
theorem imchunk3 : imLoop tbl 1500 4500 2604 1308 145 304 1418 468 35 10 = some [3517, 1717, 191, 396, 1858, 614, 50, 11] := by decide +kernel
theorem imchunk4 : imLoop tbl 1500 6000 3517 1717 191 396 1858 614 50 11 = some [4391, 2133, 247, 485, 2315, 779, 65, 15] := by decide +kernel
theorem imchunk5 : imLoop tbl 1357 7500 4391 2133 247 485 2315 779 65 15 = some [5115, 2562, 300, 566, 2783, 940, 79, 19] := by decide +kernel

end A330288

-- ===== IMSmall =====
namespace A330288

theorem adv_spec (old new c k : ℕ) (p : ℕ × ℕ) (hk : code p = k)
    (hp : p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 2)) (hc : c = cnt p old)
    (hs : new = old ∨ new = old + 1) (hn : new ≤ 51000) : adv tbl old new c k = cnt p new := by
  unfold adv
  rcases hs with rfl | rfl
  · simp [hc]
  · rw [cnt_succ, ← hc, tbl_correct _ hn, ← hk]
    simp only [code_P_eq_iff _ _ hp, true_and]

theorem imLoop_spec : ∀ f M c1 c2 c3 c4 c5 c6 c7 c8 r,
    imLoop tbl f M c1 c2 c3 c4 c5 c6 c7 c8 = some r → M + f ≤ 51000 →
    c1 = cnt (1, 1) M → c2 = cnt (1, 1) ((2 * M + 1) / 4) → c3 = cnt (1, 2) ((2 * M + 1) / 6) →
    c4 = cnt (1, 2) ((4 * M + 2) / 6) → c5 = cnt (2, 1) M → c6 = cnt (2, 1) ((2 * M + 2) / 6) →
    c7 = cnt (2, 2) M → c8 = cnt (2, 2) ((2 * M + 2) / 8) →
    (r = [cnt (1, 1) (M + f), cnt (1, 1) ((2 * (M + f) + 1) / 4), cnt (1, 2) ((2 * (M + f) + 1) / 6),
      cnt (1, 2) ((4 * (M + f) + 2) / 6), cnt (2, 1) (M + f), cnt (2, 1) ((2 * (M + f) + 2) / 6),
      cnt (2, 2) (M + f), cnt (2, 2) ((2 * (M + f) + 2) / 8)]) ∧
    ∀ M', M < M' → M' ≤ M + f → 33 ≤ M' → M' ≠ 74 → IM M' := by
  intro f
  induction f with
  | zero =>
    intro M c1 c2 c3 c4 c5 c6 c7 c8 r h _ e1 e2 e3 e4 e5 e6 e7 e8
    simp only [imLoop, Option.some.injEq] at h
    subst e1 e2 e3 e4 e5 e6 e7 e8
    exact ⟨h.symm, fun M' h1 h2 _ _ => by omega⟩
  | succ f ih =>
    intro M c1 c2 c3 c4 c5 c6 c7 c8 r h hN e1 e2 e3 e4 e5 e6 e7 e8
    rw [imLoop] at h
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    have p11 : (1, 1) = (1, 1) ∨ (1, 1) = (1, 2) ∨ (1, 1) = (2, 1) ∨ (1, 1) = (2, 2) := by simp
    have p12 : (1, 2) = (1, 1) ∨ (1, 2) = (1, 2) ∨ (1, 2) = (2, 1) ∨ (1, 2) = (2, 2) := by simp
    have p21 : (2, 1) = (1, 1) ∨ (2, 1) = (1, 2) ∨ (2, 1) = (2, 1) ∨ (2, 1) = (2, 2) := by simp
    have p22 : (2, 2) = (1, 1) ∨ (2, 2) = (1, 2) ∨ (2, 2) = (2, 1) ∨ (2, 2) = (2, 2) := by simp
    have d1 := adv_spec M (M + 1) c1 0 (1, 1) rfl p11 e1 (by omega) (by omega)
    have d2 := adv_spec ((2 * M + 1) / 4) ((2 * (M + 1) + 1) / 4) c2 0 (1, 1) rfl p11 e2 (by omega) (by omega)
    have d3 := adv_spec ((2 * M + 1) / 6) ((2 * (M + 1) + 1) / 6) c3 1 (1, 2) rfl p12 e3 (by omega) (by omega)
    have d4 := adv_spec ((4 * M + 2) / 6) ((4 * (M + 1) + 2) / 6) c4 1 (1, 2) rfl p12 e4 (by omega) (by omega)
    have d5 := adv_spec M (M + 1) c5 2 (2, 1) rfl p21 e5 (by omega) (by omega)
    have d6 := adv_spec ((2 * M + 2) / 6) ((2 * (M + 1) + 2) / 6) c6 2 (2, 1) rfl p21 e6 (by omega) (by omega)
    have d7 := adv_spec M (M + 1) c7 3 (2, 2) rfl p22 e7 (by omega) (by omega)
    have d8 := adv_spec ((2 * M + 2) / 8) ((2 * (M + 1) + 2) / 8) c8 3 (2, 2) rfl p22 e8 (by omega) (by omega)
    rw [d1, d2, d3, d4, d5, d6, d7, d8] at h hc
    obtain ⟨hr, hI⟩ := ih (M + 1) _ _ _ _ _ _ _ _ r h (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨by rw [hr]; ring_nf, ?_⟩
    intro M' h1 h2 h33 h74
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · unfold IM; rcases hc with hc | hc | hc
      · omega
      · omega
      · exact hc
    · exact hI M' hlt (by omega) h33 h74

theorem IM_small (M : ℕ) (h1 : 33 ≤ M) (h74 : M ≠ 74) (h2 : M ≤ 8857) : IM M := by
  have z : ∀ p, cnt p 0 = 0 := fun p => cnt_zero p
  have r0 := imLoop_spec 1500 0 0 0 0 0 0 0 0 0 _ imchunk0 (by norm_num) (by simp [cnt_zero]) (by simp [cnt_zero]) (by simp [cnt_zero]) (by simp [cnt_zero]) (by simp [cnt_zero]) (by simp [cnt_zero]) (by simp [cnt_zero]) (by simp [cnt_zero])
  simp only [List.cons.injEq, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, and_true] at r0
  obtain ⟨⟨e1_0, e1_1, e1_2, e1_3, e1_4, e1_5, e1_6, e1_7⟩, b0⟩ := r0
  have r1 := imLoop_spec 1500 1500 876 432 47 103 468 153 11 3 _ imchunk1 (by norm_num) (e1_0) (e1_1) (e1_2) (e1_3) (e1_4) (e1_5) (e1_6) (e1_7)
  simp only [List.cons.injEq, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, and_true] at r1
  obtain ⟨⟨e2_0, e2_1, e2_2, e2_3, e2_4, e2_5, e2_6, e2_7⟩, b1⟩ := r1
  have r2 := imLoop_spec 1500 3000 1717 876 103 191 953 323 26 7 _ imchunk2 (by norm_num) (e2_0) (e2_1) (e2_2) (e2_3) (e2_4) (e2_5) (e2_6) (e2_7)
  simp only [List.cons.injEq, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, and_true] at r2
  obtain ⟨⟨e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, e3_6, e3_7⟩, b2⟩ := r2
  have r3 := imLoop_spec 1500 4500 2604 1308 145 304 1418 468 35 10 _ imchunk3 (by norm_num) (e3_0) (e3_1) (e3_2) (e3_3) (e3_4) (e3_5) (e3_6) (e3_7)
  simp only [List.cons.injEq, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, and_true] at r3
  obtain ⟨⟨e4_0, e4_1, e4_2, e4_3, e4_4, e4_5, e4_6, e4_7⟩, b3⟩ := r3
  have r4 := imLoop_spec 1500 6000 3517 1717 191 396 1858 614 50 11 _ imchunk4 (by norm_num) (e4_0) (e4_1) (e4_2) (e4_3) (e4_4) (e4_5) (e4_6) (e4_7)
  simp only [List.cons.injEq, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, and_true] at r4
  obtain ⟨⟨e5_0, e5_1, e5_2, e5_3, e5_4, e5_5, e5_6, e5_7⟩, b4⟩ := r4
  have r5 := imLoop_spec 1357 7500 4391 2133 247 485 2315 779 65 15 _ imchunk5 (by norm_num) (e5_0) (e5_1) (e5_2) (e5_3) (e5_4) (e5_5) (e5_6) (e5_7)
  simp only [List.cons.injEq, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, and_true] at r5
  obtain ⟨⟨e6_0, e6_1, e6_2, e6_3, e6_4, e6_5, e6_6, e6_7⟩, b5⟩ := r5
  by_cases c0 : M ≤ 1500
  · exact b0 M (by omega) c0 h1 h74
  by_cases c1 : M ≤ 3000
  · exact b1 M (by omega) c1 h1 h74
  by_cases c2 : M ≤ 4500
  · exact b2 M (by omega) c2 h1 h74
  by_cases c3 : M ≤ 6000
  · exact b3 M (by omega) c3 h1 h74
  by_cases c4 : M ≤ 7500
  · exact b4 M (by omega) c4 h1 h74
  exact b5 M (by omega) (by omega) h1 h74

/-- `I(M)` for every `M ≥ 33` except `M = 74`. -/
theorem IM_all (M : ℕ) (h : 33 ≤ M) (h74 : M ≠ 74) : IM M := by
  rcases Nat.lt_or_ge M 8857 with h' | h'
  · exact IM_small M h h74 (by omega)
  · exact IM_large M h'

end A330288

-- ===== Proc1 =====
namespace A330288

theorem min_odd_eq (l : List ℕ) (o : ℕ) (ho : o % 2 = 1) (hc : 0 < l.count o)
    (hmin : ∀ v, v % 2 = 1 → 0 < l.count v → o ≤ v) : (l.filter (fun x => x % 2 == 1)).min? = some o := by
  rw [List.min?_eq_some_iff]
  refine ⟨List.mem_filter.2 ⟨List.count_pos_iff.1 hc, by simp [ho]⟩, ?_⟩
  intro b hb
  rw [List.mem_filter] at hb
  exact hmin b (by simpa using hb.2) (List.count_pos_iff.2 hb.1)

theorem min_even_eq (l : List ℕ) (e : ℕ) (he : e % 2 = 0) (hc : 0 < l.count e)
    (hmin : ∀ v, v % 2 = 0 → 0 < l.count v → e ≤ v) : (l.filter (fun x => x % 2 == 0)).min? = some e := by
  rw [List.min?_eq_some_iff]
  refine ⟨List.mem_filter.2 ⟨List.count_pos_iff.1 hc, by simp [he]⟩, ?_⟩
  intro b hb
  rw [List.mem_filter] at hb
  exact hmin b (by simpa using hb.2) (List.count_pos_iff.2 hb.1)

/-- Counts after a step that sees both parities, with `o`, `e` the least odd and even values. -/
theorem step_count (l : List ℕ) (o e : ℕ) (ho : o % 2 = 1) (hco : 0 < l.count o)
    (hmo : ∀ v, v % 2 = 1 → 0 < l.count v → o ≤ v) (he : e % 2 = 0) (hce : 0 < l.count e)
    (hme : ∀ v, v % 2 = 0 → 0 < l.count v → e ≤ v) (v : ℕ) :
    (step l).count v = (if v = o ∨ v = e then 0 else l.count v) +
      (if v = o * l.count o + e * l.count e then 1 else 0) := by
  have h1 := min_odd_eq l o ho hco hmo
  have h2 := min_even_eq l e he hce hme
  have hs : step l = (l.filter (fun x => x ≠ o ∧ x ≠ e)) ++ [o * l.count o + e * l.count e] := by
    unfold step; rw [h1, h2]
  rw [hs, List.count_append]
  congr 1
  · split_ifs with h
    · apply List.count_eq_zero_of_not_mem
      intro hm; rw [List.mem_filter] at hm; simp at hm; tauto
    · exact List.count_filter (by simp; tauto)
  · by_cases h : v = o * l.count o + e * l.count e
    · rw [if_pos h, h]; simp
    · rw [if_neg h]; simp [List.count_cons, Ne.symm h]

/-- If some parity is missing, the step does nothing. -/
theorem step_stuck (l : List ℕ) (h : (∀ v, v % 2 = 1 → l.count v = 0) ∨ (∀ v, v % 2 = 0 → l.count v = 0)) :
    step l = l := by
  rcases h with h | h
  · have : (l.filter (fun x => x % 2 == 1)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      have := h x; have hp := List.count_pos_iff.2 hx; simp; omega
    simp [step, this]
  · have : (l.filter (fun x => x % 2 == 0)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      have := h x; have hp := List.count_pos_iff.2 hx; simp; omega
    unfold step; rw [this]; cases (l.filter (fun x => x % 2 == 1)).min? <;> rfl

/-! ### The values produced by the universal run -/

def V (j : ℕ) : ℕ := (2 * j - 1) * (P j).1 + 2 * j * (P j).2

theorem V_cases (j : ℕ) (hj : 1 ≤ j) :
    (P j = (1, 1) ∧ V j = 4 * j - 1) ∨ (P j = (1, 2) ∧ V j = 6 * j - 1) ∨
    (P j = (2, 1) ∧ V j = 6 * j - 2) ∨ (P j = (2, 2) ∧ V j = 8 * j - 2) := by
  unfold V
  rcases P_cases j with h | h | h | h <;> rw [h] <;> simp <;> omega

theorem V_gt (j : ℕ) (hj : 1 ≤ j) : 4 * j - 1 ≤ V j := by
  rcases V_cases j hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Number of universal steps `j ≤ k` producing the value `v`. -/
def hits (k v : ℕ) : ℕ := ((Finset.Icc 1 k).filter (fun j => V j = v)).card

theorem hits_zero (v : ℕ) : hits 0 v = 0 := by simp [hits]

theorem hits_succ (k v : ℕ) : hits (k + 1) v = hits k v + if V (k + 1) = v then 1 else 0 := by
  unfold hits
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext j; simp [Finset.mem_Icc]; omega, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- Hits stop growing once `4j − 1` exceeds `v`. -/
theorem hits_stable (k v : ℕ) (hk : v ≤ 4 * k) : ∀ k', k ≤ k' → hits k' v = hits k v := by
  intro k' hk'
  induction k' with
  | zero => rw [show k = 0 by omega]
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hk' with rfl | hlt
    · rfl
    · rw [hits_succ, ih (by omega)]
      have := V_gt (k' + 1) (by omega)
      rw [if_neg (by omega), Nat.add_zero]

end A330288

-- ===== Proc2 =====
namespace A330288

theorem V_eq_odd (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) : V j = 2 * m - 1 ↔
    (j = m / 2 ∧ m % 2 = 0 ∧ P (m / 2) = (1, 1)) ∨ (j = m / 3 ∧ m % 3 = 0 ∧ P (m / 3) = (1, 2)) := by
  constructor
  · intro h
    rcases V_cases j hj with ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩
    · left; exact ⟨by omega, by omega, by rw [show m / 2 = j by omega]; exact hP⟩
    · right; exact ⟨by omega, by omega, by rw [show m / 3 = j by omega]; exact hP⟩
    · omega
    · omega
  · rintro (⟨rfl, h2, hp⟩ | ⟨rfl, h3, hp⟩)
    · rcases V_cases (m / 2) hj with ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ <;>
        rw [hP] at hp <;> simp at hp; omega
    · rcases V_cases (m / 3) hj with ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ <;>
        rw [hP] at hp <;> simp at hp; omega

theorem V_eq_even (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) : V j = 2 * m ↔
    (j = (m + 1) / 3 ∧ m % 3 = 2 ∧ P ((m + 1) / 3) = (2, 1)) ∨
    (j = (m + 1) / 4 ∧ m % 4 = 3 ∧ P ((m + 1) / 4) = (2, 2)) := by
  constructor
  · intro h
    rcases V_cases j hj with ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩
    · omega
    · omega
    · left; exact ⟨by omega, by omega, by rw [show (m + 1) / 3 = j by omega]; exact hP⟩
    · right; exact ⟨by omega, by omega, by rw [show (m + 1) / 4 = j by omega]; exact hP⟩
  · rintro (⟨rfl, h2, hp⟩ | ⟨rfl, h3, hp⟩)
    · rcases V_cases ((m + 1) / 3) hj with ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ <;>
        rw [hP] at hp <;> simp at hp; omega
    · rcases V_cases ((m + 1) / 4) hj with ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ <;>
        rw [hP] at hp <;> simp at hp; omega

theorem hits_odd_gen (m : ℕ) (hm : 1 ≤ m) : ∀ k, hits k (2 * m - 1) =
    (if m % 2 = 0 ∧ P (m / 2) = (1, 1) ∧ m / 2 ≤ k then 1 else 0) +
    (if m % 3 = 0 ∧ P (m / 3) = (1, 2) ∧ m / 3 ≤ k then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    rw [hits_zero, if_neg (fun h => by have := h.1; have := h.2.2; omega),
      if_neg (fun h => by have := h.1; have := h.2.2; omega)]
  | succ k ih =>
    rw [hits_succ, ih]
    have key := V_eq_odd (k + 1) m (by omega) hm
    by_cases hv : V (k + 1) = 2 * m - 1
    · rw [if_pos hv]; have k2 := key.1 hv
      by_cases x2 : P (m / 2) = (1, 1) <;> by_cases x3 : P (m / 3) = (1, 2) <;>
        simp only [x2, x3, and_true, and_false, true_and, false_and, or_false, false_or] at k2 ⊢ <;> split_ifs <;> omega
    · rw [if_neg hv]; have k2 : ¬ _ := fun h => hv (key.2 h)
      by_cases x2 : P (m / 2) = (1, 1) <;> by_cases x3 : P (m / 3) = (1, 2) <;>
        simp only [x2, x3, and_true, and_false, true_and, false_and, or_false, false_or, not_or, not_and] at k2 ⊢ <;>
        split_ifs <;> omega

theorem hits_even_gen (m : ℕ) (hm : 1 ≤ m) : ∀ k, hits k (2 * m) =
    (if m % 3 = 2 ∧ P ((m + 1) / 3) = (2, 1) ∧ (m + 1) / 3 ≤ k then 1 else 0) +
    (if m % 4 = 3 ∧ P ((m + 1) / 4) = (2, 2) ∧ (m + 1) / 4 ≤ k then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    rw [hits_zero, if_neg (fun h => by have := h.1; have := h.2.2; omega),
      if_neg (fun h => by have := h.1; have := h.2.2; omega)]
  | succ k ih =>
    rw [hits_succ, ih]
    have key := V_eq_even (k + 1) m (by omega) hm
    by_cases hv : V (k + 1) = 2 * m
    · rw [if_pos hv]; have k2 := key.1 hv
      by_cases x2 : P ((m + 1) / 3) = (2, 1) <;> by_cases x3 : P ((m + 1) / 4) = (2, 2) <;>
        simp only [x2, x3, and_true, and_false, true_and, false_and, or_false, false_or] at k2 ⊢ <;> split_ifs <;> omega
    · rw [if_neg hv]; have k2 : ¬ _ := fun h => hv (key.2 h)
      by_cases x2 : P ((m + 1) / 3) = (2, 1) <;> by_cases x3 : P ((m + 1) / 4) = (2, 2) <;>
        simp only [x2, x3, and_true, and_false, true_and, false_and, or_false, false_or, not_or, not_and] at k2 ⊢ <;>
        split_ifs <;> omega

/-- The recursion counts hits: `1 + #{j : V j = 2m−1} = a_m` once `m ≤ 2k`. -/
theorem hits_odd (m k : ℕ) (hm : 1 ≤ m) (hk : m ≤ 2 * k + 1) : hits k (2 * m - 1) + 1 = (P m).1 := by
  rw [hits_odd_gen m hm, P_fst m hm]
  have : ∀ c : Prop, ∀ [Decidable c], (if c ∧ True then 1 else 0) = (if c then 1 else 0) := by intros; simp
  by_cases h2 : m % 2 = 0 ∧ P (m / 2) = (1, 1) <;> by_cases h3 : m % 3 = 0 ∧ P (m / 3) = (1, 2)
  · rw [if_pos ⟨h2.1, h2.2, by omega⟩, if_pos ⟨h3.1, h3.2, by omega⟩, if_pos h2, if_pos h3]
  · rw [if_pos ⟨h2.1, h2.2, by omega⟩, if_neg (fun h => h3 ⟨h.1, h.2.1⟩), if_pos h2, if_neg h3]
  · rw [if_neg (fun h => h2 ⟨h.1, h.2.1⟩), if_pos ⟨h3.1, h3.2, by omega⟩, if_neg h2, if_pos h3]
  · rw [if_neg (fun h => h2 ⟨h.1, h.2.1⟩), if_neg (fun h => h3 ⟨h.1, h.2.1⟩), if_neg h2, if_neg h3]

theorem hits_even (m k : ℕ) (hm : 1 ≤ m) (hk : m ≤ 2 * k + 1) : hits k (2 * m) + 1 = (P m).2 := by
  rw [hits_even_gen m hm, P_snd m hm]
  by_cases h2 : m % 3 = 2 ∧ P ((m + 1) / 3) = (2, 1) <;> by_cases h3 : m % 4 = 3 ∧ P ((m + 1) / 4) = (2, 2)
  · rw [if_pos ⟨h2.1, h2.2, by omega⟩, if_pos ⟨h3.1, h3.2, by omega⟩, if_pos h2, if_pos h3]
  · rw [if_pos ⟨h2.1, h2.2, by omega⟩, if_neg (fun h => h3 ⟨h.1, h.2.1⟩), if_pos h2, if_neg h3]
  · rw [if_neg (fun h => h2 ⟨h.1, h.2.1⟩), if_pos ⟨h3.1, h3.2, by omega⟩, if_neg h2, if_pos h3]
  · rw [if_neg (fun h => h2 ⟨h.1, h.2.1⟩), if_neg (fun h => h3 ⟨h.1, h.2.1⟩), if_neg h2, if_neg h3]

/-- Every value is produced at most once. -/
theorem hits_le_one (k v : ℕ) : hits k v ≤ 1 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have : hits k 0 = 0 := by
      unfold hits; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj; have := V_gt j (by simp at hj; omega); simp at hj; omega
    omega
  rcases Nat.even_or_odd v with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h := hits_even_gen m (by omega) k
    have h2 := snd_le_two m; rw [P_snd m (by omega)] at h2
    rw [show v = 2 * m by omega, h]
    split_ifs at h2 ⊢ <;> simp_all <;> omega
  · have h := hits_odd_gen (m + 1) (by omega) k
    have h2 := fst_le_two (m + 1); rw [P_fst (m + 1) (by omega)] at h2
    rw [show v = 2 * (m + 1) - 1 by omega, h]
    split_ifs at h2 ⊢ <;> simp_all <;> omega

end A330288

-- ===== Proc3 =====
namespace A330288

theorem count_range'_one (n v : ℕ) : (List.range' 1 n).count v = if 1 ≤ v ∧ v ≤ n then 1 else 0 := by
  rw [List.count_range' (by norm_num)]
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨v - 1, by omega, by omega⟩

/-- **Lemma 2.1.** For `2k ≤ n`, the first `k` steps on `1..n` are the universal steps: values `≤ 2k`
are gone, and every larger value `v` has multiplicity `[v ≤ n] + #{j ≤ k : V j = v}`. -/
theorem phase1 (n : ℕ) : ∀ k, 2 * k ≤ n → ∀ v, (step^[k] (List.range' 1 n)).count v =
    if v ≤ 2 * k then 0 else (if v ≤ n then 1 else 0) + hits k v := by
  intro k
  induction k with
  | zero =>
    intro _ v
    simp only [Function.iterate_zero, id, count_range'_one, hits_zero]
    split_ifs <;> omega
  | succ k ih =>
    intro hk v
    rw [Function.iterate_succ_apply']
    have ihk := ih (by omega)
    set L := step^[k] (List.range' 1 n) with hL
    have co : L.count (2 * k + 1) = (P (k + 1)).1 := by
      rw [ihk, if_neg (by omega), if_pos (by omega)]
      have := hits_odd (k + 1) k (by omega) (by omega)
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at this; omega
    have ce : L.count (2 * k + 2) = (P (k + 1)).2 := by
      rw [ihk, if_neg (by omega), if_pos (by omega)]
      have := hits_even (k + 1) k (by omega) (by omega)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega] at this; omega
    have f1 := fst_pos (k + 1); have f2 := snd_pos (k + 1)
    have hsc := step_count L (2 * k + 1) (2 * k + 2) (by omega) (by omega)
      (fun u hu hc => by rw [ihk] at hc; split_ifs at hc <;> omega) (by omega) (by omega)
      (fun u hu hc => by rw [ihk] at hc; split_ifs at hc <;> omega) v
    have hw : (2 * k + 1) * L.count (2 * k + 1) + (2 * k + 2) * L.count (2 * k + 2) = V (k + 1) := by
      rw [co, ce, V]; congr 2 <;> omega
    rw [hsc, hw, ihk, hits_succ]
    have hV := V_gt (k + 1) (by omega)
    by_cases h1 : v = 2 * k + 1 ∨ v = 2 * k + 2
    · have a1 : v ≤ 2 * (k + 1) := by omega
      have a2 : ¬ (v = V (k + 1)) := by omega
      rw [if_pos h1, if_pos a1, if_neg a2]
    · rw [if_neg h1]
      by_cases h2 : v ≤ 2 * k
      · have a1 : v ≤ 2 * (k + 1) := by omega
        have a2 : ¬ (v = V (k + 1)) := by omega
        rw [if_pos h2, if_pos a1, if_neg a2]
      · have a1 : ¬ (v ≤ 2 * (k + 1)) := by omega
        rw [if_neg h2, if_neg a1]
        by_cases h3 : v = V (k + 1)
        · rw [if_pos h3, if_pos h3.symm]; ring
        · rw [if_neg h3, if_neg (Ne.symm h3)]; ring

end A330288

-- ===== Proc4 =====
namespace A330288

/-- Distinct odd values `≤ 4M+1` present. -/
def poolC (M : ℕ) (L : List ℕ) : ℕ := ((Finset.range (4 * M + 2)).filter (fun v => v % 2 = 1 ∧ 0 < L.count v)).card
/-- Odd values `≤ 4M+1` present twice. -/
def dblC (M : ℕ) (L : List ℕ) : ℕ := ((Finset.range (4 * M + 2)).filter (fun v => v % 2 = 1 ∧ L.count v = 2)).card
/-- Distinct even values present. -/
def evC (L : List ℕ) : ℕ := (L.toFinset.filter (fun v => v % 2 = 0)).card

def Inv (M : ℕ) (L : List ℕ) : Prop :=
  (∀ v ≤ 2 * M, L.count v = 0) ∧ (∀ v, v % 2 = 1 → v ≤ 4 * M + 1 → L.count v ≤ 2)

theorem exists_min (p : ℕ → Prop) [DecidablePred p] (h : ∃ v, p v) : ∃ m, p m ∧ ∀ v, p v → m ≤ v :=
  ⟨Nat.find h, Nat.find_spec h, fun v hv => Nat.find_min' h hv⟩

theorem card_erase_filter (S : Finset ℕ) (q q' : ℕ → Prop) [DecidablePred q] [DecidablePred q'] (o : ℕ)
    (h : ∀ v ∈ S, q' v ↔ q v ∧ v ≠ o) : (S.filter q').card + (if o ∈ S ∧ q o then 1 else 0) = (S.filter q).card := by
  have e : S.filter q' = (S.filter q).erase o := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hq⟩; have := (h v hv).1 hq; exact ⟨this.2, hv, this.1⟩
    · rintro ⟨hne, hv, hq⟩; exact ⟨hv, (h v hv).2 ⟨hq, hne⟩⟩
  rw [e]
  split_ifs with ho
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ho)]
    have : 0 < (S.filter q).card := Finset.card_pos.2 ⟨o, Finset.mem_filter.2 ho⟩
    omega
  · rw [Finset.erase_eq_of_notMem (fun hm => ho (Finset.mem_filter.1 hm)), Nat.add_zero]

/-- One step keeps the invariant and does not decrease `pool − evens − doubles`. -/
theorem phi_step (M : ℕ) (L : List ℕ) (hI : Inv M L) (hp : 1 ≤ poolC M L) :
    Inv M (step L) ∧ poolC M L + evC (step L) + dblC M (step L) ≤ poolC M (step L) + evC L + dblC M L := by
  by_cases hboth : (∃ v, v % 2 = 1 ∧ 0 < L.count v) ∧ (∃ v, v % 2 = 0 ∧ 0 < L.count v)
  swap
  · have hs : step L = L := by
      apply step_stuck
      by_contra hc; push_neg at hc
      obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hc
      exact hboth ⟨⟨a, ha, Nat.pos_of_ne_zero ha'⟩, ⟨b, by omega, Nat.pos_of_ne_zero hb'⟩⟩
    rw [hs]; exact ⟨hI, le_rfl⟩
  obtain ⟨o, ⟨ho, hco⟩, hmo⟩ := exists_min _ hboth.1
  obtain ⟨e, ⟨he, hce⟩, hme⟩ := exists_min _ hboth.2
  obtain ⟨hI1, hI2⟩ := hI
  -- the least odd value lies in the pool
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hp
  simp only [Finset.mem_filter, Finset.mem_range] at hu
  have ho4 : o ≤ 4 * M + 1 := by have := hmo u ⟨hu.2.1, hu.2.2⟩; omega
  have ho2 : 2 * M + 1 ≤ o := by
    by_contra h; have := hI1 o (by omega); omega
  have he2 : 2 * M + 2 ≤ e := by
    by_contra h; have := hI1 e (by omega); omega
  have co2 := hI2 o ho ho4
  set w := o * L.count o + e * L.count e with hw
  have hw4 : 4 * M + 3 ≤ w := by
    have : o * 1 ≤ o * L.count o := Nat.mul_le_mul_left _ hco
    have : e * 1 ≤ e * L.count e := Nat.mul_le_mul_left _ hce
    omega
  have hcnt := step_count L o e ho hco (fun v hv hc => hmo v ⟨hv, hc⟩) he hce (fun v hv hc => hme v ⟨hv, hc⟩)
  have hwpar : w % 2 = 0 ↔ L.count o = 2 := by
    have h1 : (o * L.count o) % 2 = L.count o % 2 := by rw [Nat.mul_mod, ho]; simp
    have h2 : (e * L.count e) % 2 = 0 := by rw [Nat.mul_mod, he]; simp
    omega
  refine ⟨⟨fun v hv => ?_, fun v hv hv4 => ?_⟩, ?_⟩
  · rw [hcnt, if_neg (by omega)]; split_ifs <;> simp_all <;> omega
  · rw [hcnt, if_neg (show ¬ v = w by omega)]
    have := hI2 v hv hv4; split_ifs <;> omega
  · -- pool loses exactly `o`
    have hpool := card_erase_filter (Finset.range (4 * M + 2)) (fun v => v % 2 = 1 ∧ 0 < L.count v)
      (fun v => v % 2 = 1 ∧ 0 < (step L).count v) o (by
        intro v hv; simp only [Finset.mem_range] at hv
        rw [hcnt, if_neg (show ¬ v = w by omega)]
        by_cases h1 : v = o
        · subst h1; simp
        · by_cases h2 : v = e
          · subst h2; simp; omega
          · rw [if_neg (by tauto)]; simp [h1])
    rw [if_pos ⟨by simp; omega, ho, hco⟩] at hpool
    -- doubles lose `o` iff it was doubled
    have hdbl := card_erase_filter (Finset.range (4 * M + 2)) (fun v => v % 2 = 1 ∧ L.count v = 2)
      (fun v => v % 2 = 1 ∧ (step L).count v = 2) o (by
        intro v hv; simp only [Finset.mem_range] at hv
        rw [hcnt, if_neg (show ¬ v = w by omega)]
        by_cases h1 : v = o
        · subst h1; simp
        · by_cases h2 : v = e
          · subst h2; simp; omega
          · rw [if_neg (by tauto)]; simp [h1])
    -- evens: lose `e`, gain at most `w`
    have hev : evC (step L) + 1 ≤ evC L + (if w % 2 = 0 then 1 else 0) := by
      unfold evC
      have hsub : (step L).toFinset.filter (fun v => v % 2 = 0) ⊆
          ((L.toFinset.filter (fun v => v % 2 = 0)).erase e) ∪ (if w % 2 = 0 then {w} else ∅) := by
        intro v hv
        simp only [Finset.mem_filter, List.mem_toFinset] at hv
        have hc := List.count_pos_iff.2 hv.1
        rw [hcnt] at hc
        by_cases hvw : v = w
        · subst hvw; simp [hv.2]
        · rw [if_neg hvw] at hc
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, List.mem_toFinset]
          left
          split_ifs at hc with h
          · omega
          · exact ⟨by tauto, List.count_pos_iff.1 (by omega), hv.2⟩
      have hemem : e ∈ L.toFinset.filter (fun v => v % 2 = 0) := by
        simp [List.count_pos_iff.1 hce, he]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ((L.toFinset.filter (fun v => v % 2 = 0)).erase e) (if w % 2 = 0 then {w} else ∅)
      rw [Finset.card_erase_of_mem hemem] at h2
      have hpos : 0 < (L.toFinset.filter (fun v => v % 2 = 0)).card := Finset.card_pos.2 ⟨e, hemem⟩
      by_cases hw0 : w % 2 = 0
      · rw [if_pos hw0] at h1 h2 ⊢; rw [Finset.card_singleton] at h2; omega
      · rw [if_neg hw0] at h1 h2 ⊢; rw [Finset.card_empty] at h2; omega
    unfold poolC dblC
    have hd : (if o ∈ Finset.range (4 * M + 2) ∧ (o % 2 = 1 ∧ L.count o = 2) then 1 else 0) =
        (if w % 2 = 0 then 1 else 0) := by
      by_cases h : L.count o = 2
      · rw [if_pos ⟨by simp; omega, ho, h⟩, if_pos (hwpar.2 h)]
      · rw [if_neg (fun h' => h h'.2.2), if_neg (fun h' => h (hwpar.1 h'))]
    rw [hd] at hdbl
    omega

end A330288

-- ===== Proc5 =====
namespace A330288

theorem phase2 (M : ℕ) (L0 : List ℕ) (hI : Inv M L0) (hΦ : evC L0 + dblC M L0 + 1 ≤ poolC M L0) :
    ∀ t, Inv M (step^[t] L0) ∧ evC (step^[t] L0) + dblC M (step^[t] L0) + 1 ≤ poolC M (step^[t] L0) := by
  intro t
  induction t with
  | zero => exact ⟨hI, hΦ⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := phi_step M _ ih.1 (by omega)
    exact ⟨h1, by have := ih.2; omega⟩

theorem odd_of_pool (M : ℕ) (L : List ℕ) (h : 1 ≤ poolC M L) : ∃ x ∈ L, x % 2 = 1 := by
  obtain ⟨u, hu⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_filter, Finset.mem_range] at hu
  exact ⟨u, List.count_pos_iff.1 hu.2.2, hu.2.1⟩

theorem cnt_Icc (p : ℕ × ℕ) (a : ℕ) : ∀ b, a ≤ b →
    ((Finset.Icc (a + 1) b).filter (fun j => P j = p)).card + cnt p a = cnt p b := by
  intro b hb
  induction b with
  | zero => rw [show a = 0 by omega]; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hb with rfl | hlt
    · simp
    · rw [show Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) by
        ext j; simp [Finset.mem_Icc]; omega, Finset.filter_insert, cnt_succ, ← ih (by omega)]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]; ring
      · ring

theorem V_inj (M j j' : ℕ) (hj : j ∈ Finset.Icc 1 M) (hj' : j' ∈ Finset.Icc 1 M) (h : V j = V j') : j = j' := by
  by_contra hne
  have : 2 ≤ hits M (V j) := by
    unfold hits
    have hs : ({j, j'} : Finset ℕ) ⊆ (Finset.Icc 1 M).filter (fun i => V i = V j) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [Finset.mem_filter, hj]
      · exact Finset.mem_filter.2 ⟨hj', h.symm⟩
    have := Finset.card_le_card hs
    rw [Finset.card_pair hne] at this; exact this
  have := hits_le_one M (V j); omega

/-- `I(M)` gives the initial potential: `pool ≥ evens + doubles + 1` after step `M`. -/
theorem init_phi (n M : ℕ) (hn : 66 ≤ n) (h74 : n / 2 ≠ 74) (hM : M = n / 2) :
    Inv M (step^[M] (List.range' 1 n)) ∧
      evC (step^[M] (List.range' 1 n)) + dblC M (step^[M] (List.range' 1 n)) + 1 ≤
        poolC M (step^[M] (List.range' 1 n)) := by
  set L0 := step^[M] (List.range' 1 n) with hL0
  have hc : ∀ v, L0.count v = if v ≤ 2 * M then 0 else (if v ≤ n then 1 else 0) + hits M v :=
    phase1 n M (by omega)
  have hIM := IM_all M (by omega) (by omega)
  unfold IM at hIM
  refine ⟨⟨fun v hv => by rw [hc, if_pos hv], fun v _ _ => by
    rw [hc]; have := hits_le_one M v; split_ifs <;> omega⟩, ?_⟩
  -- the four index sets
  set J1 := (Finset.Icc ((2 * M + 1) / 4 + 1) M).filter (fun j => P j = (1, 1)) with hJ1
  set J2 := (Finset.Icc ((2 * M + 1) / 6 + 1) ((4 * M + 2) / 6)).filter (fun j => P j = (1, 2)) with hJ2
  set K1 := (Finset.Icc ((2 * M + 2) / 6 + 1) M).filter (fun j => P j = (2, 1)) with hK1
  set K2 := (Finset.Icc ((2 * M + 2) / 8 + 1) M).filter (fun j => P j = (2, 2)) with hK2
  have e1 := cnt_Icc (1, 1) ((2 * M + 1) / 4) M (by omega)
  have e2 := cnt_Icc (1, 2) ((2 * M + 1) / 6) ((4 * M + 2) / 6) (by omega)
  have e3 := cnt_Icc (2, 1) ((2 * M + 2) / 6) M (by omega)
  have e4 := cnt_Icc (2, 2) ((2 * M + 2) / 8) M (by omega)
  rw [← hJ1] at e1; rw [← hJ2] at e2; rw [← hK1] at e3; rw [← hK2] at e4
  have inJ : ∀ j ∈ J1 ∪ J2, j ∈ Finset.Icc 1 M := by
    intro j hj; simp only [hJ1, hJ2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
  have inK : ∀ j ∈ K1 ∪ K2, j ∈ Finset.Icc 1 M := by
    intro j hj; simp only [hK1, hK2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
  -- pool lower bound
  have hpool : (J1 ∪ J2).card ≤ poolC M L0 := by
    rw [← Finset.card_image_of_injOn (f := V) (fun a ha b hb h => V_inj M a b (inJ a ha) (inJ b hb) h)]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    have hjM := inJ j hj
    simp only [Finset.mem_Icc] at hjM
    have hh : 1 ≤ hits M (V j) := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hjM, rfl⟩⟩
    simp only [hJ1, hJ2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hj
    rcases V_cases j hjM.1 with ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ <;>
      rcases hj with ⟨hr, hq⟩ | ⟨hr, hq⟩ <;> rw [hP] at hq <;> simp at hq <;>
      simp only [Finset.mem_filter, Finset.mem_range] <;> rw [hc, hV] <;> rw [hV] at hh <;> split_ifs <;> omega
  have hdisj : Disjoint J1 J2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [hJ1, hJ2, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2
  rw [Finset.card_union_of_disjoint hdisj] at hpool
  -- evens upper bound
  have hev : evC L0 ≤ K1.card + K2.card := by
    have : evC L0 ≤ ((K1 ∪ K2).image V).card := by
      unfold evC; apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_filter, List.mem_toFinset] at hv
      have hcp := List.count_pos_iff.2 hv.1
      rw [hc] at hcp
      split_ifs at hcp with h1 h2
      · omega
      · omega
      · obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < hits M v by omega)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        refine Finset.mem_image.2 ⟨j, ?_, hj.2⟩
        simp only [hK1, hK2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        rcases V_cases j hj.1.1 with ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ | ⟨hP, hV⟩ <;> rw [hV] at hj
        · omega
        · omega
        · left; exact ⟨⟨by omega, hj.1.2⟩, hP⟩
        · right; exact ⟨⟨by omega, hj.1.2⟩, hP⟩
    exact this.trans (Finset.card_image_le.trans (Finset.card_union_le _ _))
  -- doubles: only `n`
  have hdbl : dblC M L0 ≤ 1 := by
    unfold dblC
    have : (Finset.range (4 * M + 2)).filter (fun v => v % 2 = 1 ∧ L0.count v = 2) ⊆ {n} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      obtain ⟨hvr, hvo, hv2⟩ := hv
      rw [hc] at hv2
      have := hits_le_one M v
      simp only [Finset.mem_singleton]
      by_cases a : v ≤ 2 * M
      · rw [if_pos a] at hv2; omega
      · rw [if_neg a] at hv2
        by_cases b : v ≤ n
        · omega
        · rw [if_neg b] at hv2; omega
    exact (Finset.card_le_card this).trans (by simp)
  clear_value J1 J2 K1 K2
  omega

/-- For `n ≥ 66` (except `n = 148, 149`), every list of the process on `1..n` contains an odd element. -/
theorem odd_always (n : ℕ) (hn : 66 ≤ n) (h74 : n / 2 ≠ 74) (k : ℕ) : ∃ x ∈ step^[k] (List.range' 1 n), x % 2 = 1 := by
  rcases Nat.lt_or_ge k (n / 2) with hk | hk
  · refine ⟨2 * k + 1, List.count_pos_iff.1 ?_, by omega⟩
    rw [phase1 n k (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · obtain ⟨hI, hΦ⟩ := init_phi n (n / 2) hn h74 rfl
    have := (phase2 _ _ hI hΦ (k - n / 2)).2
    rw [← Function.iterate_add_apply, show k - n / 2 + n / 2 = k by omega] at this
    have h1 : 1 ≤ poolC (n / 2) (step^[k] (List.range' 1 n)) := by omega
    exact odd_of_pool _ _ h1

end A330288

-- ===== Small =====
namespace A330288

def chk : ℕ → List ℕ → Bool
  | 0, l => l.any (fun x => x % 2 == 1) && decide (step l = l)
  | f + 1, l => l.any (fun x => x % 2 == 1) && chk f (step l)

theorem iterate_fix (l : List ℕ) (h : step l = l) : ∀ k, step^[k] l = l := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

theorem chk_spec : ∀ f l, chk f l = true → ∀ k, ∃ x ∈ step^[k] l, x % 2 = 1 := by
  intro f
  induction f with
  | zero =>
    intro l h k
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
    rw [iterate_fix l h.2]; exact h.1
  | succ f ih =>
    intro l h k
    simp only [chk, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    cases k with
    | zero => exact h.1
    | succ k => rw [Function.iterate_succ_apply]; exact ih _ h.2 k

def chkRange (a b : ℕ) : Bool := (List.range' a (b + 1 - a)).all (fun n => chk n (List.range' 1 n))

theorem small_ok1 : chkRange 41 52 = true := by decide +kernel
theorem small_ok2 : chkRange 53 60 = true := by decide +kernel
theorem small_ok3 : chkRange 61 65 = true := by decide +kernel
theorem small_ok4 : chkRange 148 148 = true := by decide +kernel
theorem small_ok5 : chkRange 149 149 = true := by decide +kernel

theorem chkRange_spec (a b n : ℕ) (h : chkRange a b = true) (h1 : a ≤ n) (h2 : n ≤ b) (k : ℕ) :
    ∃ x ∈ step^[k] (List.range' 1 n), x % 2 = 1 := by
  have := List.all_eq_true.1 h n (by rw [List.mem_range'_1]; omega)
  exact chk_spec n _ this k

theorem odd_small (n : ℕ) (h1 : 41 ≤ n) (h2 : n ≤ 65 ∨ n = 148 ∨ n = 149) (k : ℕ) :
    ∃ x ∈ step^[k] (List.range' 1 n), x % 2 = 1 := by
  rcases h2 with h2 | rfl | rfl
  · rcases Nat.lt_or_ge n 53 with h | h
    · exact chkRange_spec 41 52 n small_ok1 h1 (by omega) k
    rcases Nat.lt_or_ge n 61 with h' | h'
    · exact chkRange_spec 53 60 n small_ok2 h (by omega) k
    · exact chkRange_spec 61 65 n small_ok3 h' h2 k
  · exact chkRange_spec 148 148 148 small_ok4 le_rfl le_rfl k
  · exact chkRange_spec 149 149 149 small_ok5 le_rfl le_rfl k

end A330288

namespace A330288

theorem H2_proof : ∀ n : ℕ, 41 ≤ n → ∀ k : ℕ,
    (∃ x ∈ step^[k] (List.range' 1 n), x % 2 = 0) → ∃ x ∈ step^[k] (List.range' 1 n), x % 2 = 1 := by
  intro n hn k _
  by_cases hs : n ≤ 65 ∨ n = 148 ∨ n = 149
  · exact odd_small n hn hs k
  · exact odd_always n (by omega) (by omega) k

end A330288

namespace A330288R1

/-- The claim for 1 ≤ n ≤ 40. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 40 → (OMA.S_oeis_a330288.a n % 2 = 0 ↔ n = 4)

/-- The core: for n ≥ 41, whenever the list after k steps has an even element, it also has an
odd one. -/
def H2 : Prop :=
  ∀ n : ℕ, 41 ≤ n → ∀ k : ℕ,
    (∃ x ∈ OMA.S_oeis_a330288.step^[k] (List.range' 1 n), x % 2 = 0) →
      ∃ x ∈ OMA.S_oeis_a330288.step^[k] (List.range' 1 n), x % 2 = 1

open OMA.S_oeis_a330288

lemma step_of_no_odd (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 0) : step l = l := by
  have hf : l.filter (fun x => x % 2 == 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := h x hx
    simp; omega
  simp [step, hf]

lemma step_of_no_even (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 1) : step l = l := by
  have hf : l.filter (fun x => x % 2 == 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := h x hx
    simp; omega
  unfold step
  rw [hf]
  cases (l.filter (fun x => x % 2 == 1)).min? <;> rfl

lemma two_le_length_of_mem {l : List ℕ} {o e : ℕ} (ho : o ∈ l) (he : e ∈ l) (hne : o ≠ e) :
    2 ≤ l.length := by
  have hnd : [o, e].Nodup := by simp [hne]
  have hsub : [o, e] ⊆ l := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  simpa using hnd.length_le_of_subset hsub

/-- A step that sees both parities: it shortens the list and leaves it nonempty. -/
lemma step_shrinks (l : List ℕ) (ho : ∃ x ∈ l, x % 2 = 1) (he : ∃ x ∈ l, x % 2 = 0) :
    (step l).length < l.length ∧ step l ≠ [] := by
  obtain ⟨o, hmo⟩ : ∃ o, (l.filter (fun x => x % 2 == 1)).min? = some o := by
    cases hm : (l.filter (fun x => x % 2 == 1)).min? with
    | none =>
      rw [List.min?_eq_none_iff, List.filter_eq_nil_iff] at hm
      obtain ⟨x, hx, hx1⟩ := ho
      exact absurd (by simpa using hx1) (hm x hx)
    | some o => exact ⟨o, rfl⟩
  obtain ⟨e, hme⟩ : ∃ e, (l.filter (fun x => x % 2 == 0)).min? = some e := by
    cases hm : (l.filter (fun x => x % 2 == 0)).min? with
    | none =>
      rw [List.min?_eq_none_iff, List.filter_eq_nil_iff] at hm
      obtain ⟨x, hx, hx0⟩ := he
      exact absurd (by simpa using hx0) (hm x hx)
    | some e => exact ⟨e, rfl⟩
  have hoM : o ∈ l.filter (fun x => x % 2 == 1) := List.min?_mem hmo
  have heM : e ∈ l.filter (fun x => x % 2 == 0) := List.min?_mem hme
  simp only [List.mem_filter] at hoM heM
  have hoe : o ≠ e := by
    intro h; subst h; simp at hoM heM; omega
  have hstep : step l = (l.filter (fun x => x ≠ o ∧ x ≠ e)) ++
      [o * l.count o + e * l.count e] := by
    simp only [step, hmo, hme]
  refine ⟨?_, by simp [hstep]⟩
  rw [hstep, List.length_append, List.length_singleton]
  set q : ℕ → Bool := fun x => decide (x ≠ o ∧ x ≠ e) with hq
  have hsplit := List.length_eq_countP_add_countP q (l := l)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsplit
  have h2 : 2 ≤ (l.filter (fun a => decide ¬ q a = true)).length :=
    two_le_length_of_mem (by simp [q, hoM.1]) (by simp [q, heM.1]) hoe
  omega

/-- Once a parity class is missing, the process is stuck. -/
lemma iterate_stuck (l : List ℕ) (h : step l = l) (k : ℕ) : step^[k] l = l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

/-- If the list after `k` steps still has both parities, every earlier list did, so the length
dropped by at least `k`. -/
lemma length_le_of_both (l : List ℕ) : ∀ k : ℕ,
    (∃ x ∈ step^[k] l, x % 2 = 1) → (∃ x ∈ step^[k] l, x % 2 = 0) →
      (step^[k] l).length + k ≤ l.length := by
  intro k
  induction k generalizing l with
  | zero => intro _ _; simp
  | succ k ih =>
    intro ho he
    rw [Function.iterate_succ_apply] at ho he ⊢
    by_cases hb : (∃ x ∈ l, x % 2 = 1) ∧ (∃ x ∈ l, x % 2 = 0)
    · have := (step_shrinks l hb.1 hb.2).1
      have := ih (step l) ho he
      omega
    · have hs : step l = l := by
        by_cases h1 : ∃ x ∈ l, x % 2 = 1
        · have h0 : ∀ x ∈ l, x % 2 = 1 := by
            intro x hx
            by_contra hc
            exact hb ⟨h1, x, hx, by omega⟩
          exact step_of_no_even l h0
        · apply step_of_no_odd
          intro x hx
          by_contra hc
          exact h1 ⟨x, hx, by omega⟩
      rw [hs] at ho he ⊢
      exfalso
      rw [iterate_stuck l hs] at ho he
      exact hb ⟨ho, he⟩

/-- The list never becomes empty. -/
lemma iterate_ne_nil (l : List ℕ) (hl : l ≠ []) : ∀ k : ℕ, step^[k] l ≠ [] := by
  intro k
  induction k with
  | zero => simpa using hl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hb : (∃ x ∈ step^[k] l, x % 2 = 1) ∧ (∃ x ∈ step^[k] l, x % 2 = 0)
    · exact (step_shrinks _ hb.1 hb.2).2
    · by_cases h1 : ∃ x ∈ step^[k] l, x % 2 = 1
      · rw [step_of_no_even]
        · exact ih
        · intro x hx
          by_contra hc
          exact hb ⟨h1, x, hx, by omega⟩
      · rw [step_of_no_odd]
        · exact ih
        · intro x hx
          by_contra hc
          exact h1 ⟨x, hx, by omega⟩

lemma foldr_max_mem : ∀ l : List ℕ, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: t, _ => by
    have ih := foldr_max_mem (y :: t) (by simp)
    simp only [List.foldr_cons] at ih ⊢
    rcases max_choice x ((y :: t).foldr max 0) with h | h
    · rw [List.foldr_cons] at h; rw [h]; simp
    · rw [List.foldr_cons] at h; rw [h]; exact List.mem_cons_of_mem _ ih

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330288.main := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 40
  · exact h1 n hn hsmall
  · have hbig : 41 ≤ n := by omega
    set L := step^[n] (List.range' 1 n) with hL
    -- No even element survives: otherwise H2 gives an odd one, and both parities after `n` steps
    -- would force the length below zero.
    have hnoeven : ∀ x ∈ L, x % 2 = 1 := by
      intro x hx
      by_contra hc
      have he : ∃ x ∈ L, x % 2 = 0 := ⟨x, hx, by omega⟩
      have ho := h2 n hbig n he
      have hlen := length_le_of_both (List.range' 1 n) n ho he
      rw [← hL, List.length_range'] at hlen
      have hne : L ≠ [] := iterate_ne_nil (List.range' 1 n) (by
        intro h; have := congrArg List.length h; simp at this; omega) n
      have : L.length ≠ 0 := by simpa using hne
      omega
    have hne : L ≠ [] := iterate_ne_nil (List.range' 1 n) (by
      intro h; have := congrArg List.length h; simp at this; omega) n
    have hmem := foldr_max_mem L hne
    have hodd := hnoeven _ hmem
    have : a n = L.foldr max 0 := rfl
    constructor
    · intro h; omega
    · intro h; omega

end A330288R1


namespace A330288R1

set_option maxRecDepth 100000 in
theorem H1_proof : H1 := by
  intro n h1 h40
  interval_cases n <;> decide

theorem H2_proof : H2 := A330288.H2_proof

end A330288R1

theorem OMA.solution : type_of% @OMA.S_oeis_a330288.main :=
  A330288R1.main A330288R1.H1_proof A330288R1.H2_proof
