import Target
import Mathlib.Tactic

private def e4feH : List ℕ := [0, 2, 12, 14, 18, 20, 30, 32]

private def e4feSmallPrimes : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 109, 139, 149, 163, 167, 211]

private def e4feR2310 : List ℕ := [599, 809, 1019, 1259, 1469, 1679]

private def e4feMod2310Ok (r : ℕ) : Bool :=
  e4feH.all fun h =>
    (r + h) % 2 != 0 && (r + h) % 3 != 0 && (r + h) % 5 != 0 &&
    (r + h) % 7 != 0 && (r + h) % 11 != 0

private def e4feAllPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => P lo
  | lo, k + 1 => e4feAllPow2 P lo k && e4feAllPow2 P (lo + 2 ^ k) k

private lemma e4feAllPow2_spec (P : ℕ → Bool) :
    ∀ (k lo : ℕ), e4feAllPow2 P lo k = true → ∀ x : ℕ, lo ≤ x → x < lo + 2 ^ k → P x = true
  | 0, lo, h, x, h1, h2 => by
      have : x = lo := by omega
      subst this
      simpa [e4feAllPow2] using h
  | k + 1, lo, h, x, h1, h2 => by
      simp only [e4feAllPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      by_cases hx : x < lo + 2 ^ k
      · exact e4feAllPow2_spec P k lo h.1 x h1 hx
      · exact e4feAllPow2_spec P k (lo + 2 ^ k) h.2 x (by omega) (by omega)

private def e4feCheckR2310 (r : ℕ) : Bool :=
  decide (2310 ≤ r) || !e4feMod2310Ok r || decide (r ∈ e4feR2310)

private lemma e4fe_r2310_all : e4feAllPow2 e4feCheckR2310 0 12 = true := by decide

private def e4feHasFactor (m : ℕ) : Bool :=
  e4feH.any fun h => e4feSmallPrimes.any fun p => decide (1 < p ∧ p < m + h ∧ (m + h) % p = 0)

private def e4feCheckQ (q : ℕ) : Bool :=
  decide (288 ≤ q) ||
  e4feR2310.all fun r =>
    let m := 2310 * q + r
    decide (663569 ≤ m) || e4feHasFactor m

private lemma e4fe_q_all : e4feAllPow2 e4feCheckQ 0 9 = true := by decide

private lemma e4fe_mem_finset {h : ℕ} (hh : h ∈ e4feH) :
    h ∈ ({0, 2, 12, 14, 18, 20, 30, 32} : Finset ℕ) := by
  simp only [e4feH, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma e4fe_not_octuple_of_factor {m : ℕ} (hf : e4feHasFactor m = true) :
    ¬ octuplePrime m := by
  intro hoct
  unfold e4feHasFactor at hf
  rw [List.any_eq_true] at hf
  obtain ⟨h, hh, hp_any⟩ := hf
  rw [List.any_eq_true] at hp_any
  obtain ⟨p, _, hp_cond⟩ := hp_any
  rw [decide_eq_true_eq] at hp_cond
  obtain ⟨hp1, hplt, hmod⟩ := hp_cond
  have hprime : (m + h).Prime := hoct h (e4fe_mem_finset hh)
  have hdvd : p ∣ m + h := Nat.dvd_of_mod_eq_zero hmod
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | h2 <;> omega

private lemma e4fe_octuple_mod2310 {m : ℕ} (hm11 : 11 < m) (hoct : octuplePrime m) :
    e4feMod2310Ok (m % 2310) = true := by
  unfold e4feMod2310Ok
  rw [List.all_eq_true]
  intro h hh
  have hprime : (m + h).Prime := hoct h (e4fe_mem_finset hh)
  have hdiv : ∀ p : ℕ, p ∈ ([2, 3, 5, 7, 11] : List ℕ) → (m + h) % p ≠ 0 := by
    intro p hp h0
    have hplt : p < m + h := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
    have hp1 : 1 < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hprime.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
  have h2 : (m % 2310 + h) % 2 ≠ 0 := by have := hdiv 2 (by decide); omega
  have h3 : (m % 2310 + h) % 3 ≠ 0 := by have := hdiv 3 (by decide); omega
  have h5 : (m % 2310 + h) % 5 ≠ 0 := by have := hdiv 5 (by decide); omega
  have h7 : (m % 2310 + h) % 7 ≠ 0 := by have := hdiv 7 (by decide); omega
  have h11 : (m % 2310 + h) % 11 ≠ 0 := by have := hdiv 11 (by decide); omega
  have h2' : (m % 2310 + h) % 2 = 1 := by omega
  simp [h2', h3, h5, h7, h11]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_⟩
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro m hm hoct
    by_cases hm11 : m ≤ 11
    · interval_cases m
      · exact (by norm_num : ¬ Nat.Prime (0 + 0)) (hoct 0 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (1 + 0)) (hoct 0 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (2 + 2)) (hoct 2 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (3 + 12)) (hoct 12 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (4 + 0)) (hoct 0 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (5 + 20)) (hoct 20 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (6 + 0)) (hoct 0 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (7 + 2)) (hoct 2 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (8 + 0)) (hoct 0 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (9 + 0)) (hoct 0 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (10 + 0)) (hoct 0 (by decide))
      · exact (by norm_num : ¬ Nat.Prime (11 + 14)) (hoct 14 (by decide))
    · push Not at hm11
      have hmod_ok : e4feMod2310Ok (m % 2310) = true := e4fe_octuple_mod2310 hm11 hoct
      have hr_lt : m % 2310 < 2310 := Nat.mod_lt m (by omega)
      have hr_check : e4feCheckR2310 (m % 2310) = true :=
        e4feAllPow2_spec e4feCheckR2310 12 0 e4fe_r2310_all (m % 2310) (Nat.zero_le _) (by omega)
      unfold e4feCheckR2310 at hr_check
      have hnot_ge : ¬ (2310 ≤ m % 2310) := by omega
      simp only [hnot_ge, decide_false, Bool.false_or, hmod_ok, Bool.not_true, decide_eq_true_eq] at hr_check
      have hq_lt : m / 2310 < 288 := by omega
      have hq_check : e4feCheckQ (m / 2310) = true :=
        e4feAllPow2_spec e4feCheckQ 9 0 e4fe_q_all (m / 2310) (Nat.zero_le _) (by omega)
      unfold e4feCheckQ at hq_check
      have hnot_qge : ¬ (288 ≤ m / 2310) := by omega
      simp only [hnot_qge, decide_false, Bool.false_or, List.all_eq_true] at hq_check
      have hres := hq_check (m % 2310) hr_check
      have hdiv_mod : 2310 * (m / 2310) + m % 2310 = m := Nat.div_add_mod m 2310
      rw [hdiv_mod] at hres
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hres
      rcases hres with hge | hf
      · omega
      · exact e4fe_not_octuple_of_factor hf hoct
