module

public import RepulsiveChaos.Infra.Flow

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical

/-- The density is jointly `C¹` near every point of the open padded window. -/
lemma density_hasFDerivAt {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {u0 : ℝ} (hu0 : u0 ∈ paddedWindow T pad) (z : Phase) :
    HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, z)) (u0, z) := by
  have hW : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hopen : paddedWindow T pad ×ˢ (univ : Set Phase) ∈ nhds (u0, z) :=
    (hW.prod isOpen_univ).mem_nhds ⟨hu0, mem_univ _⟩
  have hca : ContDiffAt ℝ 4 (fun p : ℝ × Phase => f p.1 p.2) (u0, z) :=
    hf.smooth.contDiffAt hopen
  exact (hca.differentiableAt (by norm_num)).hasFDerivAt

/-- Chain rule for `log f` along a curve whose velocity derivative is `F`: the transport
terms cancel by the equation, leaving `-⟨score, F - E⟩`. -/
lemma logf_hasDerivAt {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {u0 : ℝ} (hu0 : u0 ∈ paddedWindow T pad) (p : ℝ → Phase) (F : Pos)
    (hp : HasDerivAt p ((p u0).2, F) u0) :
    HasDerivAt (fun u => Real.log (f u (p u)))
      (-inner ℝ (score f u0 (p u0)) (F - E f u0 (p u0).1)) u0 := by
  have hD := density_hasFDerivAt hf hu0 (p u0)
  have hΦ : HasDerivAt (fun u : ℝ => (u, p u)) ((1:ℝ), ((p u0).2, F)) u0 :=
    (hasDerivAt_id' u0).prodMk hp
  have hcomp := hD.comp_hasDerivAt u0 hΦ
  have hne : f u0 (p u0) ≠ 0 := (hf.positive u0 hu0 (p u0)).ne'
  have hlog := hcomp.log hne
  -- the equation removes the mean-field part of the time-space derivative
  have hEq := hf.equation u0 hu0 (p u0)
  have hsplit : ((1:ℝ), ((p u0).2, F)) = ((1:ℝ), ((p u0).2, E f u0 (p u0).1)) +
      ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    ext <;> simp
  have hD1 : fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, p u0) ((1:ℝ), ((p u0).2, F)) =
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, p u0)
        ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    rw [hsplit, map_add, hEq, zero_add]
  -- the velocity slice of `f` at fixed position
  have hL : HasFDerivAt (fun y : Pos => ((u0, ((p u0).1, y)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ Pos Pos)) (p u0).2 :=
    (hasFDerivAt_const u0 (p u0).2).prodMk (hasFDerivAt_prodMk_right (p u0).1 (p u0).2)
  have hh := hD.comp (p u0).2 hL
  have hG : HasFDerivAt (fun y : Pos => Real.log (f u0 ((p u0).1, y)))
      ((f u0 (p u0))⁻¹ • ((fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (u0, p u0)).comp
        ((0 : Pos →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ Pos Pos)))) (p u0).2 :=
    hh.log hne
  have hval : fderiv ℝ (fun y : Pos => Real.log (f u0 ((p u0).1, y))) (p u0).2 (F - E f u0 (p u0).1) =
      (f u0 (p u0))⁻¹ * fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (u0, p u0)
        ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    rw [hG.fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.inr_apply, smul_eq_mul]
  have hscore : -inner ℝ (score f u0 (p u0)) (F - E f u0 (p u0).1) =
      fderiv ℝ (fun y : Pos => Real.log (f u0 ((p u0).1, y))) (p u0).2 (F - E f u0 (p u0).1) := by
    unfold score gradient
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    simp
  refine hlog.congr_deriv ?_
  rw [hD1, div_eq_inv_mul]
  exact hval.symm.trans hscore.symm

/-- Trajectory derivative of one particle's phase on a good path. -/
lemma flow_hasDerivAt {N : ℕ} {δ σ : ℝ} {Z : Config N} (hZ : Z ∈ goodInitial δ σ) (u0 : ℝ)
    (i : Fin N) :
    HasDerivAt (fun u => particleFlow δ σ u Z i)
      ((particleFlow δ σ u0 Z i).2, force δ σ (particleFlow δ σ u0 Z) i) u0 := by
  have hex : ∃ γ : ℝ → Config N, IsEntireTrajectory δ σ Z γ := hZ
  have hfl : ∀ u, particleFlow δ σ u Z = Classical.choose hex u := by
    intro u
    simp only [particleFlow, dif_pos hZ]
  have hd := (hasDerivAt_pi.1 ((Classical.choose_spec hex).2.2 u0)) i
  simp only [hfl]
  exact hd

/-- On a good path the likelihood is a constant minus the sum of the log densities
along the flow (the transported density is exact). -/
lemma likelihood_eq_log_sum {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) {Z : Config N}
    (hZ : Z ∈ goodInitial δ σ) {u : ℝ} (hu : u ∈ paddedWindow T pad) :
    likelihood δ σ f u Z =
      Real.log (∏ i, f 0 (Z i)) - ∑ i, Real.log (f u (particleFlow δ σ u Z i)) := by
  have hdv := (particleLaw_density_proof hN hσ hσ' hf).2.2.2 u Z hZ
  have hprod : Real.log (∏ i, f u (particleFlow δ σ u Z i)) =
      ∑ i, Real.log (f u (particleFlow δ σ u Z i)) :=
    Real.log_prod (fun i _ => (hf.positive u hu _).ne')
  unfold likelihood
  rw [if_pos hZ, hdv, referenceDensity, hprod]

/-- Derivative of the likelihood along a good path, in the explicit form
`∑ᵢ ⟨score, force - E⟩` at the current configuration. -/
lemma likelihood_hasDerivAt {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) {Z : Config N}
    (hZ : Z ∈ goodInitial δ σ) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    HasDerivAt (fun u => likelihood δ σ f u Z)
      (∑ i, inner ℝ (score f t (particleFlow δ σ t Z i))
        (force δ σ (particleFlow δ σ t Z) i - E f t (particleFlow δ σ t Z i).1)) t := by
  have hsum : HasDerivAt (fun u => ∑ i, Real.log (f u (particleFlow δ σ u Z i)))
      (∑ i, -inner ℝ (score f t (particleFlow δ σ t Z i))
        (force δ σ (particleFlow δ σ t Z) i - E f t (particleFlow δ σ t Z i).1)) t := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
      (A := fun i u => Real.log (f u (particleFlow δ σ u Z i)))
      (A' := fun i => -inner ℝ (score f t (particleFlow δ σ t Z i))
        (force δ σ (particleFlow δ σ t Z) i - E f t (particleFlow δ σ t Z i).1))
      (fun i _ => logf_hasDerivAt hf ht (fun u => particleFlow δ σ u Z i)
        (force δ σ (particleFlow δ σ t Z) i) (flow_hasDerivAt hZ t i))
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  have hev : (fun u => likelihood δ σ f u Z) =ᶠ[nhds t]
      (fun u => Real.log (∏ i, f 0 (Z i)) - ∑ i, Real.log (f u (particleFlow δ σ u Z i))) := by
    filter_upwards [(show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds ht] with u hu
    exact likelihood_eq_log_sum hf hN hσ hσ' hZ hu
  have hfin := ((hasDerivAt_const t (Real.log (∏ i, f 0 (Z i)))).sub hsum).congr_of_eventuallyEq hev
  convert hfin using 1
  simp [Finset.sum_neg_distrib]

/-- An odd kernel vanishes at the origin. -/
lemma odd_zero' {K : Pos → Pos} (hK : ∀ x, K (-x) = -K x) : K 0 = 0 := by
  have h := hK 0
  rw [neg_zero] at h
  have h2 : (2:ℝ) • K 0 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel (K 0)
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Symmetric pair sum over ordered pairs `i < j`. -/
lemma pair_sum_symm {N : ℕ} (g : Fin N → Fin N → ℝ) (hd : ∀ i, g i i = 0) :
    ∑ i, ∑ j, g i j = ∑ i, ∑ j ∈ Finset.Ioi i, (g i j + g j i) := by
  have hI : ∀ i : Fin N, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    intro i; ext j; simp
  have hsplit : ∀ i j, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp [hd]
    · simp [h, not_lt.2 h.le]
  have hsw : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g j i else 0) := by
    rw [Finset.sum_comm]
  simp only [hI, Finset.sum_filter]
  calc ∑ i, ∑ j, g i j
      = ∑ i, ∑ j, ((if i < j then g i j else 0) + (if j < i then g i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = ∑ i, ∑ j, (if i < j then g i j else 0) + ∑ i, ∑ j, (if i < j then g j i else 0) := by
        simp only [Finset.sum_add_distrib]
        rw [hsw]
    _ = ∑ i, ∑ j, (if i < j then (g i j + g j i) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp

/-- The force written as a pair sum of score differences (oddness of the kernel). -/
lemma pair_force_sum {N : ℕ} (K : Pos → Pos) (hK : ∀ x, K (-x) = -K x)
    (s x : Fin N → Pos) (c : ℝ) :
    ∑ i, inner ℝ (s i) (c • ∑ j ∈ Finset.univ.erase i, K (x i - x j)) =
      c * ∑ i, ∑ j ∈ Finset.Ioi i, inner ℝ (s i - s j) (K (x i - x j)) := by
  set g : Fin N → Fin N → ℝ := fun i j => inner ℝ (s i) (K (x i - x j)) with hg
  have hd : ∀ i, g i i = 0 := by
    intro i; simp [hg, sub_self, odd_zero' hK]
  have hgodd : ∀ i j, g j i = -inner ℝ (s j) (K (x i - x j)) := by
    intro i j
    simp only [hg]
    rw [← neg_sub (x i) (x j), hK, inner_neg_right]
  have hpair : ∀ i j, inner ℝ (s i - s j) (K (x i - x j)) = g i j + g j i := by
    intro i j
    have h := hgodd i j
    simp only [hg] at h ⊢
    rw [inner_sub_left]
    linarith
  have hL : ∀ i, inner ℝ (s i) (c • ∑ j ∈ Finset.univ.erase i, K (x i - x j)) = c * ∑ j, g i j := by
    intro i
    rw [inner_smul_right, inner_sum, Finset.sum_erase]
    all_goals simp [sub_self, odd_zero' hK, hg]
  simp only [hL, ← Finset.mul_sum]
  congr 1
  rw [pair_sum_symm g hd]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hpair i j).symm

/-- Norm of the force sum `N⁻¹ ∑_{j ≠ i} K(x_i - x_j)` is bounded by the kernel bound. -/
lemma force_sum_norm_le {N : ℕ} (hN : 1 ≤ N) (K : Pos → Pos) {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M)
    (x : Fin N → Pos) (i : Fin N) :
    ‖(N:ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, K (x i - x j)‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hcard : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hS : ‖∑ j ∈ Finset.univ.erase i, K (x i - x j)‖ ≤ ((N:ℝ) - 1) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i, ‖K (x i - x j)‖
        ≤ ∑ j ∈ Finset.univ.erase i, M := Finset.sum_le_sum fun j _ => hM _
      _ = ((N - 1 : ℕ) : ℝ) * M := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ((N:ℝ) - 1) * M := by
          rw [Nat.cast_sub hN]; simp
  rw [norm_smul, norm_inv, Real.norm_natCast]
  calc (N:ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, K (x i - x j)‖
      ≤ (N:ℝ)⁻¹ * (((N:ℝ) - 1) * M) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ M := by
        rw [inv_mul_le_iff₀ hNpos]
        nlinarith

lemma mem_window_of_Icc {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ Icc 0 T) : t ∈ paddedWindow T pad :=
  Set.mem_Ioo.2 ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩

lemma coreRadius_pos' (δ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < coreRadius δ N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  unfold coreRadius
  exact Real.rpow_pos_of_pos hN0 _

lemma coreRadius_le_one' {δ : ℝ} (hδ' : δ ≤ 1/100) {N : ℕ} (hN : 1 ≤ N) :
    coreRadius δ N ≤ 1 := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold coreRadius
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

lemma coreRadius_mul_sq_le {δ : ℝ} (hδ' : δ ≤ 1/100) {N : ℕ} (hN : 1 ≤ N) :
    (N:ℝ) * (coreRadius δ N)^2 ≤ 1 := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have key : (N:ℝ) * (coreRadius δ N)^2 = (N:ℝ)^((1:ℝ) + (-2/3+δ)*2) := by
    unfold coreRadius
    rw [Real.rpow_add hN0 1 ((-2/3+δ)*2), Real.rpow_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hN0.le]
    norm_num
  rw [key]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

lemma score_E_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖score f t z‖ ≤ C ∧ ‖E f t z.1‖ ≤ C := by
  have h := hf.field_score_derivatives t ht z 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  have h1 := norm_nonneg (E f t z.1)
  have h2 := norm_nonneg (score f t z)
  exact ⟨by linarith, by linarith⟩

lemma likelihood_zero {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (Z : Config N) :
    likelihood δ σ f 0 Z = 0 := by
  by_cases hZ : Z ∈ goodInitial δ σ
  · have hdv := (particleLaw_density_proof hN hσ hσ' hf).2.2.2 0 Z hZ
    have hz : particleFlow δ σ 0 Z = Z := (particleFlow_grp hN hσ hσ').1 Z
    unfold likelihood
    rw [if_pos hZ, hdv, referenceDensity, hz, sub_self]
  · unfold likelihood
    rw [if_neg hZ]

end RepulsiveChaos
