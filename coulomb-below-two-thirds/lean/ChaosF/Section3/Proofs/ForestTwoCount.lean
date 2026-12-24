module

public import ChaosF.Section3.Proofs.ForestTwoDet
public import ChaosF.Section3.Proofs.ForestOneCount
public import ChaosF.Section3.Proofs.ForestOneLevelAux

/-! # Counting the types of the second forest estimate (`fo2_Ty`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

lemma fo2_sc_nonneg (e : ℝ) (N : ℕ) : 0 ≤ sc e N := by
  unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma fo2_fls_nonneg (β : ℝ) (N : ℕ) (k Λ g U : ℝ) (hk : 0 ≤ k) (hΛ : 0 ≤ Λ) (hU : 0 ≤ U) :
    0 ≤ forestListSize β N k g U Λ := by
  unfold forestListSize
  refine mul_nonneg hΛ (div_nonneg (mul_nonneg (mul_nonneg hk (sq_nonneg _))
    (fo2_sc_nonneg _ _)) (mul_nonneg (fo2_sc_nonneg _ _) (le_min zero_le_one hU)))

/-- The constant of the grid count: `c_N = 2((2N)^(14m+35)+1)`. -/
noncomputable def fo2_c (N m : ℕ) : ℝ := 2 * (((2 * N : ℕ) : ℝ) ^ (14 * m + 35) + 1)

lemma fo2_c_pos (N m : ℕ) : 0 < fo2_c N m := by
  unfold fo2_c; positivity

lemma fo2_log_c (N m : ℕ) (hN : 2 ≤ N) : Real.log (fo2_c N m) ≤ (14 * (m : ℝ) + 37) * logScale N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (14 * m + 35) := one_le_pow₀ (by push_cast; linarith)
  have hle : fo2_c N m ≤ ((2 * N : ℕ) : ℝ) ^ (14 * m + 37) := by
    unfold fo2_c
    have h4 : (4 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have : ((2 * N : ℕ) : ℝ) ^ (14 * m + 37) = ((2 * N : ℕ) : ℝ) ^ (14 * m + 35) *
        ((2 * N : ℕ) : ℝ) ^ 2 := by rw [← pow_add]
    rw [this]; nlinarith
  calc Real.log (fo2_c N m) ≤ Real.log (((2 * N : ℕ) : ℝ) ^ (14 * m + 37)) :=
        Real.log_le_log (fo2_c_pos N m) hle
    _ = (14 * (m : ℝ) + 37) * logScale N := by
        rw [Real.log_pow, fo_logScale]; push_cast; ring

/-- Subsets of a set `s` of size at most `x`: at most `exp(x log c_N)` of them. -/
lemma fo2_filter_card {α : Type*} [DecidableEq α] (s : Finset α) (N m : ℕ) (hN : 2 ≤ N)
    (hs : s.card ≤ (2 * N) ^ (14 * m + 35)) (x : ℝ) (hx : 0 ≤ x) :
    ((s.powerset.filter (fun σ => (σ.card : ℝ) ≤ x)).card : ℝ) ≤
      Real.exp (x * Real.log (fo2_c N m)) := by
  have hcpos := fo2_c_pos N m
  have hlog : 0 ≤ Real.log (fo2_c N m) := by
    apply Real.log_nonneg
    unfold fo2_c
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (14 * m + 35) :=
      one_le_pow₀ (by push_cast; linarith)
    linarith
  have hfl : (s.powerset.filter (fun σ => (σ.card : ℝ) ≤ x)) =
      s.powerset.filter (fun σ => σ.card ≤ ⌊x⌋₊) :=
    Finset.filter_congr (fun σ _ => (Nat.le_floor_iff hx).symm)
  have hfc := fo_card_sub s ⌊x⌋₊
  rw [hfl]
  have hs' : ((s.card : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (14 * m + 35) := by
    have := (Nat.cast_le (α := ℝ)).2 hs
    push_cast at this ⊢; exact this
  have hc1 : ((2 * (s.card + 1) : ℕ) : ℝ) ≤ fo2_c N m := by
    unfold fo2_c; push_cast at hs' ⊢; linarith
  have hpow : ((((2 * (s.card + 1)) ^ ⌊x⌋₊ : ℕ)) : ℝ) ≤ fo2_c N m ^ ⌊x⌋₊ := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by push_cast at hc1; exact hc1) _
  have hc : fo2_c N m ^ ⌊x⌋₊ = Real.exp (⌊x⌋₊ * Real.log (fo2_c N m)) := by
    rw [Real.exp_nat_mul, Real.exp_log hcpos]
  have hfx : (⌊x⌋₊ : ℝ) * Real.log (fo2_c N m) ≤ x * Real.log (fo2_c N m) :=
    mul_le_mul_of_nonneg_right (Nat.floor_le hx) hlog
  calc ((s.powerset.filter (fun σ => σ.card ≤ ⌊x⌋₊)).card : ℝ)
      ≤ (((2 * (s.card + 1)) ^ ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfc
    _ ≤ fo2_c N m ^ ⌊x⌋₊ := hpow
    _ = Real.exp (⌊x⌋₊ * Real.log (fo2_c N m)) := hc
    _ ≤ Real.exp (x * Real.log (fo2_c N m)) := Real.exp_le_exp.2 hfx

/-- The admissible grid lists at the `l`-th speed have at most `exp(log c · forestListSize)` elements. -/
lemma fo2_fam_card (N m : ℕ) (hN : 2 ≤ N) (K β k Λ : ℝ) (hk : 0 ≤ k) (hΛ : 0 ≤ Λ) (l : ℕ) :
    ((fo2_fam N m K β k Λ l).card : ℝ) ≤
      Real.exp (Real.log (fo2_c N m) * forestListSize β N k EStar (fo2_U N l) Λ) := by
  have hlog : 0 ≤ Real.log (fo2_c N m) := by
    apply Real.log_nonneg
    unfold fo2_c
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (14 * m + 35) :=
      one_le_pow₀ (by push_cast; linarith)
    linarith
  have hU0 : 0 ≤ fo2_U N l := by
    unfold fo2_U; exact mul_nonneg (by positivity) (div_nonneg (fo2_sc_nonneg _ _) (by norm_num))
  have hf : 0 ≤ forestListSize β N k EStar (fo2_U N l) Λ :=
    fo2_fls_nonneg β N k Λ EStar (fo2_U N l) hk hΛ hU0
  unfold fo2_fam
  split_ifs with hU
  · rw [mul_comm]
    exact fo2_filter_card _ N m hN (fo_card m N hN EStar K (fo2_U N l)).1 _ hf
  · simp only [Finset.card_singleton, Nat.cast_one]
    exact Real.one_le_exp (mul_nonneg hlog hf)

/-- The product of the family counts over `Fin nl`. -/
lemma fo2_fam_prod_card (N m nl : ℕ) (hN : 2 ≤ N) (K β k Λ F : ℝ) (hk : 0 ≤ k) (hΛ : 0 ≤ Λ)
    (hF : ∀ l < nl, forestListSize β N k EStar (fo2_U N l) Λ ≤ F) :
    ((Fintype.piFinset fun l : Fin nl => fo2_fam N m K β k Λ l.1).card : ℝ) ≤
      Real.exp (Real.log (fo2_c N m) * (nl * F)) := by
  have hlog : 0 ≤ Real.log (fo2_c N m) := by
    apply Real.log_nonneg
    unfold fo2_c
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (14 * m + 35) :=
      one_le_pow₀ (by push_cast; linarith)
    linarith
  rw [Fintype.card_piFinset]
  push_cast
  have hnn : ∀ l : Fin nl, 0 ≤ forestListSize β N k EStar (fo2_U N l.1) Λ := by
    intro l
    exact fo2_fls_nonneg β N k Λ EStar _ hk hΛ (by
      unfold fo2_U; exact mul_nonneg (by positivity) (div_nonneg (fo2_sc_nonneg _ _) (by norm_num)))
  calc ∏ l : Fin nl, ((fo2_fam N m K β k Λ l.1).card : ℝ)
      ≤ ∏ l : Fin nl, Real.exp (Real.log (fo2_c N m) * forestListSize β N k EStar (fo2_U N l.1) Λ) :=
        by gcongr with l; exact fo2_fam_card N m hN K β k Λ hk hΛ l.1
    _ = Real.exp (∑ l : Fin nl, Real.log (fo2_c N m) * forestListSize β N k EStar (fo2_U N l.1) Λ) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (fo2_c N m) * (nl * F)) := by
        apply Real.exp_le_exp.2
        calc ∑ l : Fin nl, Real.log (fo2_c N m) * forestListSize β N k EStar (fo2_U N l.1) Λ
            ≤ ∑ _l : Fin nl, Real.log (fo2_c N m) * F :=
              Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hF l.1 l.2) hlog)
          _ = Real.log (fo2_c N m) * (nl * F) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- The types of the bad events: a family of grid lists, a set of grid velocities, the number `r`
of ordinary roots and the number `n` of additions, with `k/2 - γk ≤ n m₀`. -/
noncomputable def fo2_Ty (N m nl m₀ : ℕ) (K β k Λ γ : ℝ) :
    Finset ((Fin nl → Finset VisitTest) × Finset Pos × ℕ × ℕ) :=
  ((Fintype.piFinset fun l : Fin nl => fo2_fam N m K β k Λ l.1) ×ˢ
    ((fo_Vg N m).powerset.filter (fun W => (W.card : ℝ) ≤ γ * k)) ×ˢ
    (range (⌊γ * k⌋₊ + 1) ×ˢ range (⌊k⌋₊ + 1))).filter
      (fun ty => k / 2 - γ * k ≤ (ty.2.2.2 : ℝ) * (m₀ : ℝ))

lemma fo2_Ty_card (N m nl m₀ : ℕ) (hN : 2 ≤ N) (K β k Λ γ F : ℝ) (hk : 0 ≤ k) (hΛ : 0 ≤ Λ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hF : ∀ l < nl, forestListSize β N k EStar (fo2_U N l) Λ ≤ F)
    (hFk : Real.log (fo2_c N m) * (nl * F) ≤ k) :
    ((fo2_Ty N m nl m₀ K β k Λ γ).card : ℝ) ≤
      Real.exp k * Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k) := by
  unfold fo2_Ty
  refine le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_product]
  push_cast
  rw [Finset.card_range, Finset.card_range]
  have hA : ((Fintype.piFinset fun l : Fin nl => fo2_fam N m K β k Λ l.1).card : ℝ) ≤ Real.exp k :=
    (fo2_fam_prod_card N m nl hN K β k Λ F hk hΛ hF).trans (Real.exp_le_exp.2 hFk)
  have hB : (((fo_Vg N m).powerset.filter (fun W => (W.card : ℝ) ≤ γ * k)).card : ℝ) ≤
      Real.exp (γ * k * Real.log (fo2_c N m)) :=
    fo2_filter_card _ N m hN (fo_card m N hN EStar K 0).2 _ (mul_nonneg hγ0 hk)
  have hk1 : (k : ℝ) + 1 ≤ Real.exp k := Real.add_one_le_exp k
  have hr : ((⌊γ * k⌋₊ : ℝ)) ≤ k := by
    have := Nat.floor_le (mul_nonneg hγ0 hk)
    nlinarith
  have hn : ((⌊k⌋₊ : ℝ)) ≤ k := Nat.floor_le hk
  have hC : (((⌊γ * k⌋₊ + 1 : ℕ) : ℝ)) * (((⌊k⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.exp (2 * k) := by
    push_cast
    have h1 : (⌊γ * k⌋₊ : ℝ) + 1 ≤ Real.exp k := by linarith
    have h2 : (⌊k⌋₊ : ℝ) + 1 ≤ Real.exp k := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (Real.exp_pos k).le
    rw [two_mul, Real.exp_add]; exact h3
  have hpos : (0 : ℝ) ≤ Real.exp (γ * k * Real.log (fo2_c N m)) := (Real.exp_pos _).le
  calc ((Fintype.piFinset fun l : Fin nl => fo2_fam N m K β k Λ l.1).card : ℝ) *
        ((((fo_Vg N m).powerset.filter (fun W => (W.card : ℝ) ≤ γ * k)).card : ℝ) *
          ((⌊γ * k⌋₊ + 1 : ℕ) * (⌊k⌋₊ + 1 : ℕ)))
      ≤ Real.exp k * (Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k)) := by
        apply mul_le_mul hA _ (by positivity) (Real.exp_pos k).le
        apply mul_le_mul hB _ (by positivity) hpos
        simpa using hC
    _ = Real.exp k * Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k) := by ring

end ChaosF.Proofs
