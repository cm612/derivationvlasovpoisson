module

public import VPFPChaos.Tracking.Core.Flow.Step

/-!
# The induction step: `C^n` on the phase space gives `C^(n+1)`

The derivative of the endpoint map is the sum over a basis of the linearised flows, which are the
second components of the augmented flow started at `(z, ε e_l)`. These depend `C^n` on `z`, and
their derivatives are bounded by the induction hypothesis on the augmented family.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open Set Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

/-- The map `v ↦ c.smulRight v` as a continuous linear map into `V →L V`. -/
noncomputable def trkCF_Lc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : V →L[ℝ] ℝ) : V →L[ℝ] (V →L[ℝ] V) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ V V c

theorem trkCF_Lc_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : V →L[ℝ] ℝ) (v : V) : trkCF_Lc c v = c.smulRight v := rfl

theorem trkCF_Lc_norm_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : V →L[ℝ] ℝ) : ‖trkCF_Lc c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => by
    rw [trkCF_Lc_apply]
    exact (ContinuousLinearMap.norm_smulRight_apply c v).le)

/-- Bound on the `m`-th derivative of a finite sum of scaled outputs. -/
theorem trkCF_sum_iter_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} (u : Finset ι) (c : ι → V →L[ℝ] ℝ) (g : ι → V → V)
    {N : WithTop ℕ∞} (hg : ∀ l ∈ u, ContDiff ℝ N (g l)) {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ N)
    (z : V) (K : ℝ) (hK : ∀ l ∈ u, ‖iteratedFDeriv ℝ m (g l) z‖ ≤ K) :
    ‖iteratedFDeriv ℝ m (fun x => ∑ l ∈ u, (c l).smulRight (g l x)) z‖ ≤ ∑ l ∈ u, ‖c l‖ * K := by
  have hcd : ∀ l ∈ u, ContDiffAt ℝ (m : WithTop ℕ∞) (fun x => (c l).smulRight (g l x)) z :=
    fun l hl => (((trkCF_Lc (c l)).contDiff.comp (hg l hl)).contDiffAt).of_le hm
  rw [iteratedFDeriv_fun_sum_apply (f := fun l x => (c l).smulRight (g l x)) hcd]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have h1 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (trkCF_Lc (c l))
    ((hg l hl).contDiffAt (x := z)) hm
  have e : (fun x => (c l).smulRight (g l x)) = trkCF_Lc (c l) ∘ g l := rfl
  rw [e]
  exact h1.trans (mul_le_mul (trkCF_Lc_norm_le _) (hK l hl) (norm_nonneg _) (norm_nonneg _))

set_option maxHeartbeats 800000 in
/-- Induction step: the endpoint map of an order-`(n+2)` family is `C^(n+1)` with uniform bounds
on the derivatives of orders `1..n+1`. -/
theorem trkCF_good_succ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] (hV : trkCF_Good n (V × V)) :
    trkCF_Good (n + 1) V := by
  intro ι F hF T
  obtain ⟨M₁, hM₁⟩ := hF.bd 1 le_rfl (by omega)
  have hM : ∀ i r y, ‖fderiv ℝ (F i r) y‖ ≤ M₁ := fun i r y => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hM₁ i r y
  have hk1 : 1 ≤ n + 1 := by omega
  have hk2 : 2 ≤ n + 1 + 1 := by omega
  have haug : trkCF_Fam (n + 1) (trkCF_aug F) := trkCF_aug_fam hF hk1
  obtain ⟨M', hM'⟩ := hV ι (trkCF_aug F) haug T
  set b := Module.finBasis ℝ V with hbdef
  set S : ℝ := ∑ l, ‖b l‖ with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun l _ => norm_nonneg _)
  set D : ℝ := trkCF_Dc M₁ T with hDdef
  set ε : ℝ := 1 / ((1 + S) * (|D| + 1)) with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; positivity
  have hεinv : ε * ((1 + S) * (|D| + 1)) = 1 := by rw [hεdef]; field_simp
  have hsm : ∀ l, D * ‖ε • b l‖ ≤ 1 := by
    intro l
    have hbl : ‖b l‖ ≤ S := Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ l)
    rw [norm_smul, Real.norm_of_nonneg hεpos.le]
    have h1 : D * (ε * ‖b l‖) ≤ |D| * (ε * S) := by
      have : D ≤ |D| := le_abs_self D
      have h2 : ε * ‖b l‖ ≤ ε * S := mul_le_mul_of_nonneg_left hbl hεpos.le
      have h3 : 0 ≤ ε * ‖b l‖ := by positivity
      nlinarith [abs_nonneg D]
    have h4 : |D| * (ε * S) ≤ 1 := by nlinarith [abs_nonneg D, hεinv, hS, hεpos]
    linarith
  -- coefficients of the derivative and the constants of the bound
  set c' : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ :=
    fun l => ε⁻¹ • (b.coord l).toContinuousLinearMap with hc'def
  set A : ℝ := ∑ l, ‖c' l‖ * (|D| * ‖ε • b l‖) with hAdef
  set B : ℝ := ∑ l, ‖c' l‖ * M' with hBdef
  refine ⟨|A| + |B|, fun i s t Φ hs hst htT hΦ => ?_⟩
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
  have hc : ContinuousOn (fun p : ℝ × (V × V) => trkCF_aug F i p.1 p.2) (Icc 0 T ×ˢ univ) :=
    (trkCF_fam_joint haug hk1 i).continuousOn
  have hex : ∀ p : V × V, ∃ γ₁ : ℝ → V × V, trkCF_IsSol (trkCF_aug F i) s t γ₁ ∧ γ₁ s = p :=
    fun p => trkCF_exists_fam haug hk1 i hsub hst p
  choose γ₁ hγ₁ hγ₁s using hex
  set Φ₁ : V × V → V × V := fun p => γ₁ p t with hΦ₁def
  have hΦ₁ : ∀ p : V × V, ∃ γ : ℝ → V × V, trkCF_IsSol (trkCF_aug F i) s t γ ∧
      γ s = p ∧ Φ₁ p = γ t :=
    fun p => ⟨γ₁ p, hγ₁ p, hγ₁s p, rfl⟩
  obtain ⟨hΦ₁c, hΦ₁b⟩ := hM' i s t Φ₁ hs hst htT hΦ₁
  choose Lz hLz hLzp using fun z => trkCF_deriv_fam hF hk2 i hsub hst hΦ z
  -- the maps `g_l z = (Φ₁ (z, ε b_l)).2`
  have hgc : ∀ l, ContDiff ℝ (n : ℕ∞) (fun z : V => (Φ₁ (z, ε • b l)).2) := fun l =>
    contDiff_snd.comp (hΦ₁c.comp (contDiff_id.prodMk contDiff_const))
  have hgsl : ∀ l m, 1 ≤ m → m ≤ n → ∀ z : V,
      ‖iteratedFDeriv ℝ m (fun x : V => (Φ₁ (x, ε • b l)).2) z‖ ≤ M' := by
    intro l m hm1 hmn z
    have hmn' : (m : WithTop ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hmn
    have hf' : ContDiffAt ℝ (m : WithTop ℕ∞) (fun x : V => Φ₁ (x, ε • b l)) z :=
      ((hΦ₁c.comp (contDiff_id.prodMk contDiff_const)).contDiffAt).of_le hmn'
    have h2 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (ContinuousLinearMap.snd ℝ V V)
      hf' (le_refl (m : WithTop ℕ∞))
    have h3 := trkCF_slice_le hΦ₁c (ε • b l) z m hmn'
    have h4 : ‖iteratedFDeriv ℝ m (fun x : V => Φ₁ (x, ε • b l)) z‖ ≤ M' :=
      h3.trans (hΦ₁b m hm1 hmn (z, ε • b l))
    calc ‖iteratedFDeriv ℝ m (fun x : V => (Φ₁ (x, ε • b l)).2) z‖
        ≤ ‖ContinuousLinearMap.snd ℝ V V‖ * ‖iteratedFDeriv ℝ m (fun x : V => Φ₁ (x, ε • b l)) z‖ :=
          h2
      _ ≤ 1 * M' := mul_le_mul trkCF_snd_le h4 (norm_nonneg _) zero_le_one
      _ = M' := one_mul _
  -- the linearised flow along `ε b_l` has size at most `|D| ‖ε b_l‖`
  have hgrow : ∀ (z : V) (l : Fin (Module.finrank ℝ V)),
      ‖(Φ₁ (z, ε • b l)).2‖ ≤ |D| * ‖ε • b l‖ := by
    intro z l
    have h1 := trkCF_aug_growth (hM i) hs hst htT hc (hγ₁ (z, ε • b l)) t ⟨hst, le_rfl⟩
    rw [hγ₁s (z, ε • b l)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _))
  -- key identity: the derivative of the endpoint map on the basis vectors
  have hid : ∀ (z : V) (l : Fin (Module.finrank ℝ V)), Lz z (ε • b l) = (Φ₁ (z, ε • b l)).2 := by
    intro z l
    have hF1 := trkCF_aug_fst hsub hc (hγ₁ (z, ε • b l))
    have hz : (fun u => (γ₁ (z, ε • b l) u).1) s = z := by
      show (γ₁ (z, ε • b l) s).1 = z
      rw [hγ₁s (z, ε • b l)]
    have hlin := trkCF_aug_linear (hM i) hs hst htT hc (hγ₁ (z, ε • b l))
      (by rw [hγ₁s (z, ε • b l)]; exact hsm l)
    have key := hLzp z (fun u => (γ₁ (z, ε • b l) u).1) (fun u => (γ₁ (z, ε • b l) u).2)
      (γ₁ (z, ε • b l) s).2 hF1 hz hlin
    rw [hγ₁s (z, ε • b l)] at key
    exact key
  have hLb : ∀ (z : V) (l : Fin (Module.finrank ℝ V)),
      Lz z (b l) = ε⁻¹ • (Φ₁ (z, ε • b l)).2 := by
    intro z l
    rw [← hid z l, map_smul, smul_smul, inv_mul_cancel₀ hεpos.ne', one_smul]
  have hdec : ∀ z : V, Lz z = ∑ l, (c' l).smulRight ((Φ₁ (z, ε • b l)).2) := by
    intro z
    ext h
    have hh : h = ∑ l, b.coord l h • b l := by simp [Module.Basis.coord_apply]
    calc Lz z h = ∑ l, b.coord l h • Lz z (b l) := by
          conv_lhs => rw [hh]
          rw [map_sum]
          simp only [map_smul]
      _ = ∑ l, b.coord l h • (ε⁻¹ • (Φ₁ (z, ε • b l)).2) := by simp only [hLb z]
      _ = ∑ l, (c' l).smulRight ((Φ₁ (z, ε • b l)).2) h := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          simp [hc'def, ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm]
      _ = (∑ l, (c' l).smulRight ((Φ₁ (z, ε • b l)).2)) h := by
          simp
  have hfd : ∀ z : V, fderiv ℝ Φ z = ∑ l, (c' l).smulRight ((Φ₁ (z, ε • b l)).2) :=
    fun z => by rw [(hLz z).fderiv]; exact hdec z
  have hfd' : fderiv ℝ Φ = fun z => ∑ l, (c' l).smulRight ((Φ₁ (z, ε • b l)).2) :=
    funext hfd
  have hdiffΦ : Differentiable ℝ Φ := fun z => (hLz z).differentiableAt
  have hCn : ContDiff ℝ (n : ℕ∞) (fderiv ℝ Φ) := by
    rw [hfd']
    exact ContDiff.sum (f := fun l x => (c' l).smulRight ((Φ₁ (x, ε • b l)).2))
      (fun l _ => (trkCF_Lc (c' l)).contDiff.comp (hgc l))
  have hCΦ : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞) Φ := by
    have e : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
    rw [e]
    exact contDiff_succ_iff_fderiv.2 ⟨hdiffΦ, fun h => absurd h (by simp), hCn⟩
  refine ⟨hCΦ, fun j hj1 hj2 z => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [zero_add, norm_iteratedFDeriv_one, hfd z]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ V))),
        ‖(c' l).smulRight ((Φ₁ (z, ε • b l)).2)‖ ≤ ‖c' l‖ * (|D| * ‖ε • b l‖) := fun l _ => by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_left (hgrow z l) (norm_nonneg _)
    calc ∑ l, ‖(c' l).smulRight ((Φ₁ (z, ε • b l)).2)‖
        ≤ ∑ l, ‖c' l‖ * (|D| * ‖ε • b l‖) := Finset.sum_le_sum hterm
      _ = A := rfl
      _ ≤ |A| := le_abs_self A
      _ ≤ |A| + |B| := le_add_of_nonneg_right (abs_nonneg B)
  · have hmn : m ≤ n := by omega
    rw [← norm_iteratedFDeriv_fderiv, hfd']
    refine (trkCF_sum_iter_le Finset.univ (fun l => c' l) (fun l x => (Φ₁ (x, ε • b l)).2)
      (N := (n : ℕ∞)) (fun l _ => hgc l) (m := m) (by exact_mod_cast hmn) z M'
      (fun l _ => hgsl l m hm1 hmn z)).trans ?_
    calc ∑ l ∈ Finset.univ, ‖c' l‖ * M' = B := rfl
      _ ≤ |B| := le_abs_self B
      _ ≤ |A| + |B| := le_add_of_nonneg_left (abs_nonneg A)

/-- The endpoint maps of admissible families are `C^n` for every `n` on every finite-dimensional
space. -/
theorem trkCF_good_all (n : ℕ) : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V], trkCF_Good n V := by
  induction n with
  | zero => intro V _ _ _ _; exact trkCF_good_zero V
  | succ n ih => intro V _ _ _ _; exact trkCF_good_succ n V (ih (V × V))

end VPFPChaos.Tracking.Core.Flow
