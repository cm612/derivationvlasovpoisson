module

public import ChaosF.Section3.Proofs.LnE2
public import ChaosF.Section3.Proofs.LnP

/-! # Part F, Section 3: continuity and the bound of the functional `𝒢` (prefix `g_`, file LnE2b)

Continuity of `𝒢'` on `[t₁,t₂]` along a system, the pointwise bound `|𝒢| ≤ 2ΛV m₁²`, and the bound on
`∫𝒢'` (the continuation of `LnE2`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

lemma g_mark_cont (H a : ℝ) (hH : H ≠ 0) :
    Continuous (fun p : ℝ × Phase => mark H a p.1 p.2) := by
  unfold mark
  fun_prop

lemma g_P_cont (H V a : ℝ) (c : Phase) (hH : H ≠ 0) (hV : V ≠ 0) :
    Continuous (fun p : ℝ × Phase => la_P H V a c p.1 p.2) := by
  unfold la_P mark
  fun_prop

lemma g_Q_cont (V : ℝ) (c : Phase) :
    Continuous (fun p : ℝ × Phase => la_Q V c p.2) := by
  unfold la_Q
  fun_prop

lemma g_Sig_cont (H V a : ℝ) (c : Phase) (hH : H ≠ 0) (hV : V ≠ 0) :
    Continuous (fun p : ℝ × Phase => la_Sig H V a c p.1 p.2) := by
  unfold la_Sig
  have h1 := (g_P_cont H V a c hH hV).norm
  have h2 := (g_Q_cont V c).norm
  fun_prop

lemma g_chi_cont (ϑ H V a : ℝ) (c : Phase) (hH : H ≠ 0) (hV : V ≠ 0) :
    Continuous (fun p : ℝ × Phase => la_chi ϑ H V a c p.1 p.2) := by
  unfold la_chi
  exact (g_Sig_cont H V a c hH hV).const_smul (-ϑ) |>.rexp

lemma g_grad_cont (ϑ H V a : ℝ) (c : Phase) (hH : H ≠ 0) (hV : V ≠ 0) :
    Continuous (fun p : ℝ × Phase => la_grad ϑ H V a c p.1 p.2) := by
  unfold la_grad
  have hS := g_Sig_cont H V a c hH hV
  have hne : ∀ p : ℝ × Phase, la_Sig H V a c p.1 p.2 ≠ 0 :=
    fun p => ne_of_gt (lt_of_lt_of_le one_pos (la_Sig_ge_one H V a c p.1 p.2))
  have hdiv : Continuous (fun p : ℝ × Phase => la_chi ϑ H V a c p.1 p.2 / la_Sig H V a c p.1 p.2) :=
    (g_chi_cont ϑ H V a c hH hV).div hS hne
  have hW : Continuous (fun p : ℝ × Phase => ((p.1 - a) / H) • la_P H V a c p.1 p.2 - la_Q V c p.2) :=
    (((by fun_prop : Continuous fun p : ℝ × Phase => (p.1 - a) / H)).smul (g_P_cont H V a c hH hV)).sub
      (g_Q_cont V c)
  exact (continuous_const.mul hdiv).smul hW

lemma g_coreForce_contAt {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε) {x : Pos}
    (hx : x ≠ 0) : ContinuousAt (coreForce ζ ε) x := by
  have hr : 0 < ‖x‖ / ε := div_pos (norm_pos_iff.2 hx) hε
  have hζc : ContinuousAt ζ (‖x‖ / ε) := hζ.continuousAt (Ici_mem_nhds hr)
  have hg : ContinuousAt (coreProfile ζ) (‖x‖ / ε) := by
    unfold coreProfile
    refine ContinuousAt.add (ContinuousAt.mul hζc ?_) (ContinuousAt.mul (continuousAt_const.sub hζc) ?_)
    · exact continuousAt_id.rpow_const (Or.inl hr.ne')
    · exact continuousAt_id.rpow_const (Or.inl hr.ne')
  have hr' : ContinuousAt (fun y : Pos => ‖y‖ / ε) x := (continuous_norm.div_const ε).continuousAt
  have hprof : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖ / ε)) x :=
    ContinuousAt.comp (f := fun y : Pos => ‖y‖ / ε) hg hr'
  have hcf : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x :=
    (continuousAt_const.mul hprof).smul
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
  refine hcf.congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [coreForce, hy]

lemma g_la_g_contAt {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 ≤ r₀) : ContinuousAt (la_g ε) r₀ := by
  unfold la_g
  refine continuousAt_const.add (ContinuousAt.log (continuousAt_const.add (continuousAt_id.div_const ε)) ?_)
  have := div_nonneg hr₀ hε.le
  linarith

lemma g_la_k_contAt {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) : ContinuousAt (la_k ε) r₀ := by
  unfold la_k
  have h1 : ContinuousAt (fun r : ℝ => 1 / (ε + r)) r₀ :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)
  exact (((h1.mul continuousAt_id).sub (g_la_g_contAt hε hr₀.le)).div (continuousAt_id.pow 3)
    (pow_ne_zero _ hr₀.ne'))

lemma g_DT_jointAt {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) (w : Pos) :
    ContinuousAt (fun p : Pos × Pos => la_DT ε p.1 p.2) (x, w) := by
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr : ContinuousAt (fun p : Pos × Pos => ‖p.1‖) (x, w) :=
    (continuous_norm.comp continuous_fst).continuousAt
  have hg1 : ContinuousAt (fun p : Pos × Pos => la_g ε ‖p.1‖) (x, w) :=
    ContinuousAt.comp (f := fun p : Pos × Pos => ‖p.1‖) (g := la_g ε) (g_la_g_contAt hε (norm_nonneg x)) hr
  have hk1 : ContinuousAt (fun p : Pos × Pos => la_k ε ‖p.1‖) (x, w) :=
    ContinuousAt.comp (f := fun p : Pos × Pos => ‖p.1‖) (g := la_k ε) (g_la_k_contAt hε hr0) hr
  have hin : ContinuousAt (fun p : Pos × Pos => inner ℝ p.1 p.2) (x, w) :=
    (continuous_inner (𝕜 := ℝ)).continuousAt
  have e : (fun p : Pos × Pos => la_DT ε p.1 p.2)
      = fun p => (la_g ε ‖p.1‖ / ‖p.1‖) • p.2 + (la_k ε ‖p.1‖ * inner ℝ p.1 p.2) • p.1 := by
    funext p
    exact la_DT_apply ε p.1 p.2
  rw [e]
  exact ((hg1.div hr hr0.ne').smul continuousAt_snd).add ((hk1.mul hin).smul continuousAt_fst)

/-- Continuity on `[t₁,t₂]` of the curve `t ↦ γ t i` of a system. -/
lemma g_curve_contOn {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun t => γ t i) (Icc t₁ t₂) := fun t ht =>
  (hs.position i hi t ht).continuousWithinAt.prodMk (hs.velocity i hi t ht).continuousWithinAt

/-- Continuity of the accelerations of a system on `[t₁,t₂]`. -/
lemma g_acc_contOn {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε)
    {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hs : IsSystem ζ ε A t₁ t₂ γ f) {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun t => g_acc ζ ε A γ f t i) (Icc t₁ t₂) := by
  unfold g_acc
  have hsum : ContinuousOn (fun t => ∑ j ∈ A.erase i, coreForce ζ ε ((γ t i).1 - (γ t j).1))
      (Icc t₁ t₂) := by
    refine continuousOn_finsetSum _ fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    have hX : ContinuousOn (fun t => (γ t i).1 - (γ t j).1) (Icc t₁ t₂) :=
      (continuous_fst.comp_continuousOn (g_curve_contOn hs hi)).sub
        (continuous_fst.comp_continuousOn (g_curve_contOn hs (Finset.mem_of_mem_erase hj)))
    intro t ht
    have hne : (γ t i).1 - (γ t j).1 ≠ 0 :=
      sub_ne_zero.2 (hs.distinct t ht i hi j (Finset.mem_of_mem_erase hj) hij)
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => (γ t i).1 - (γ t j).1) (g_coreForce_contAt hζ hε hne) (hX t ht)
  exact (continuousOn_const.fun_smul hsum).fun_add (hs.exterior i hi)

/-- Continuity along a curve of a continuous function of `(t, z)`. -/
lemma g_comp_contOn {G : Type*} [TopologicalSpace G] {S : Set ℝ} {X : ℝ → Phase} (F : ℝ × Phase → G)
    (hF : Continuous F)
    (hX : ContinuousOn X S) : ContinuousOn (fun t => F (t, X t)) S := fun t ht =>
  hF.continuousAt.comp_continuousWithinAt (continuousWithinAt_id.prodMk (hX t ht))

/-- Continuity of `t ↦ B_j(z_i(t))` on `[t₁,t₂]` for distinct labels. -/
lemma g_gB_contOn {ζ : ℝ → ℝ} {ε H V a : ℝ} (hε : 0 < ε) (hH : H ≠ 0) (hV : V ≠ 0) (c : Phase)
    {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hs : IsSystem ζ ε A t₁ t₂ γ f) {i j : Fin N} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ContinuousOn (fun t => g_B ε H V a c t (γ t i) (γ t j)) (Icc t₁ t₂) := by
  have hcx : ContinuousOn (fun t => (γ t i).1 - (γ t j).1) (Icc t₁ t₂) :=
    (continuous_fst.comp_continuousOn (g_curve_contOn hs hi)).sub
      (continuous_fst.comp_continuousOn (g_curve_contOn hs hj))
  have hcw : ContinuousOn (fun t => (γ t i).2 - (γ t j).2) (Icc t₁ t₂) :=
    (continuous_snd.comp_continuousOn (g_curve_contOn hs hi)).sub
      (continuous_snd.comp_continuousOn (g_curve_contOn hs hj))
  have hT : ContinuousOn (fun t => la_T ε ((γ t i).1 - (γ t j).1)) (Icc t₁ t₂) := by
    intro t ht
    have hne : (γ t i).1 - (γ t j).1 ≠ 0 :=
      sub_ne_zero.2 (hs.distinct t ht i hi j hj hij)
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => (γ t i).1 - (γ t j).1) (la_hasFDerivAt_T hε hne).continuousAt (hcx t ht)
  have hχ : ContinuousOn (fun t => la_chi 1 H V a c t (γ t i)) (Icc t₁ t₂) :=
    g_comp_contOn (fun p : ℝ × Phase => la_chi 1 H V a c p.1 p.2) (g_chi_cont 1 H V a c hH hV)
      (g_curve_contOn hs hi)
  have hG : ContinuousOn (fun t => la_grad 1 H V a c t (γ t i)) (Icc t₁ t₂) :=
    g_comp_contOn (fun p : ℝ × Phase => la_grad 1 H V a c p.1 p.2) (g_grad_cont 1 H V a c hH hV)
      (g_curve_contOn hs hi)
  have hip : ContinuousOn (fun t => inner ℝ (la_T ε ((γ t i).1 - (γ t j).1)) ((γ t i).2 - (γ t j).2))
      (Icc t₁ t₂) :=
    ContinuousOn.inner hT hcw
  unfold g_B
  intro t ht
  exact ((hχ t ht).smul (hT t ht)).add ((hip t ht).smul (hG t ht))

/-- Continuity along a curve of a function of a pair of vectors, at a point of continuity. -/
lemma g_comp2_within {G : Type*} [TopologicalSpace G] {S : Set ℝ} {X W : ℝ → Pos} {F : Pos × Pos → G}
    {t : ℝ} (hF : ContinuousAt F (X t, W t)) (hX : ContinuousWithinAt X S t)
    (hW : ContinuousWithinAt W S t) : ContinuousWithinAt (fun u => F (X u, W u)) S t :=
  ContinuousWithinAt.comp (g := F) (f := fun u => (X u, W u)) hF.continuousWithinAt (hX.prodMk hW)
    (mapsTo_univ _ _)

/-- Continuity on `[t₁,t₂]` of `𝒢'`. -/
theorem g_Gp_contOn {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε H V a : ℝ} (hε : 0 < ε) (hH : H ≠ 0)
    (hV : V ≠ 0) (c : Phase) (A : Finset (Fin N)) {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hs : IsSystem ζ ε A t₁ t₂ γ f) : ContinuousOn (g_Gp ζ ε H V a c A γ f) (Icc t₁ t₂) := by
  unfold g_Gp
  refine continuousOn_finsetSum _ fun i hi => continuousOn_finsetSum _ fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
  have hjA : j ∈ A := Finset.mem_of_mem_erase hj
  have hX : ContinuousOn (fun t => (γ t i).1 - (γ t j).1) (Icc t₁ t₂) :=
    (continuous_fst.comp_continuousOn (g_curve_contOn hs hi)).sub
      (continuous_fst.comp_continuousOn (g_curve_contOn hs hjA))
  have hW : ContinuousOn (fun t => (γ t i).2 - (γ t j).2) (Icc t₁ t₂) :=
    (continuous_snd.comp_continuousOn (g_curve_contOn hs hi)).sub
      (continuous_snd.comp_continuousOn (g_curve_contOn hs hjA))
  have hne : ∀ t ∈ Icc t₁ t₂, (γ t i).1 - (γ t j).1 ≠ 0 := fun t ht =>
    sub_ne_zero.2 (hs.distinct t ht i hi j hjA hij)
  have hDT : ContinuousOn (fun t => la_DT ε ((γ t i).1 - (γ t j).1) ((γ t i).2 - (γ t j).2))
      (Icc t₁ t₂) := by
    intro t ht
    exact g_comp2_within (F := fun p : Pos × Pos => la_DT ε p.1 p.2)
      (g_DT_jointAt hε (hne t ht) ((γ t i).2 - (γ t j).2)) (hX t ht) (hW t ht)
  have hχi := g_comp_contOn (fun p : ℝ × Phase => la_chi 1 H V a c p.1 p.2) (g_chi_cont 1 H V a c hH hV)
    (g_curve_contOn hs hi)
  have hχj := g_comp_contOn (fun p : ℝ × Phase => la_chi 1 H V a c p.1 p.2) (g_chi_cont 1 H V a c hH hV)
    (g_curve_contOn hs hjA)
  have hgB : ContinuousOn (fun t => g_B ε H V a c t (γ t i) (γ t j)) (Icc t₁ t₂) :=
    g_gB_contOn hε hH hV c hs hi hjA hij
  have hα : ContinuousOn (fun t => g_acc ζ ε A γ f t i) (Icc t₁ t₂) := g_acc_contOn hζ hε hs hi
  have h3 : ContinuousOn (fun t => inner ℝ (la_DT ε ((γ t i).1 - (γ t j).1) ((γ t i).2 - (γ t j).2))
      ((γ t i).2 - (γ t j).2)) (Icc t₁ t₂) := ContinuousOn.inner hDT hW
  have h4 : ContinuousOn (fun t => inner ℝ (g_B ε H V a c t (γ t i) (γ t j)) (g_acc ζ ε A γ f t i))
      (Icc t₁ t₂) := ContinuousOn.inner hgB hα
  exact ((hχi.mul hχj).mul h3).add
    (ContinuousOn.mul (f := fun _ : ℝ => (2 : ℝ)) continuousOn_const (hχj.mul h4))

/-- The pointwise bound of one ordered pair term of `𝒢`. -/
lemma g_term_bound {ε H V a : ℝ} (hε : 0 < ε) (hV : 0 < V) (hH : 0 < H) (c : Phase) (t : ℝ)
    (zi zj : Phase) (Λ : ℝ) (hΛ : la_g ε ‖zi.1 - zj.1‖ ≤ Λ) :
    |la_chi 1 H V a c t zi * la_chi 1 H V a c t zj * inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)|
      ≤ 2 * Λ * V * (la_chi (1 / 2) H V a c t zi * la_chi (1 / 2) H V a c t zj) := by
  set χi := la_chi 1 H V a c t zi with hχi
  set χj := la_chi 1 H V a c t zj with hχj
  set ηi := la_chi (1 / 2) H V a c t zi with hηi
  set ηj := la_chi (1 / 2) H V a c t zj with hηj
  set Si := la_Sig H V a c t zi with hSi
  set Sj := la_Sig H V a c t zj with hSj
  have hχi0 : 0 ≤ χi := (la_chi_nonneg 1 H V a c t zi)
  have hχj0 : 0 ≤ χj := (la_chi_nonneg 1 H V a c t zj)
  have hηi0 : 0 ≤ ηi := la_chi_nonneg _ H V a c t zi
  have hηj0 : 0 ≤ ηj := la_chi_nonneg _ H V a c t zj
  have hT : ‖la_T ε (zi.1 - zj.1)‖ ≤ Λ := (la_T_norm_le hε _).trans hΛ
  have hW : ‖zi.2 - zj.2‖ ≤ V * (Si + Sj) := la_vel_pair H V a t c hV zi zj
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hT
  have hin : |inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)| ≤ Λ * (V * (Si + Sj)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hT hW (norm_nonneg _) hΛ0)
  have A1 : χi * χj * Si ≤ ηi * ηj := by
    have e1 : χi * Si ≤ ηi := by rw [mul_comm]; exact la_sig_chi_le H V a c t zi
    have e2 : χj ≤ ηj := la_chi_le_eta H V a c t zj
    calc χi * χj * Si = (χi * Si) * χj := by ring
      _ ≤ ηi * χj := mul_le_mul_of_nonneg_right e1 hχj0
      _ ≤ ηi * ηj := mul_le_mul_of_nonneg_left e2 hηi0
  have A2 : χi * χj * Sj ≤ ηi * ηj := by
    have e1 : χj * Sj ≤ ηj := by rw [mul_comm]; exact la_sig_chi_le H V a c t zj
    have e2 : χi ≤ ηi := la_chi_le_eta H V a c t zi
    calc χi * χj * Sj = χi * (χj * Sj) := by ring
      _ ≤ χi * ηj := mul_le_mul_of_nonneg_left e1 hχi0
      _ ≤ ηi * ηj := mul_le_mul_of_nonneg_right e2 hηj0
  have hsum : χi * χj * (Λ * (V * (Si + Sj))) ≤ 2 * Λ * V * (ηi * ηj) := by
    have e : χi * χj * (Λ * (V * (Si + Sj))) = (Λ * V) * (χi * χj * Si + χi * χj * Sj) := by ring
    rw [e]
    have hΛV : 0 ≤ Λ * V := mul_nonneg hΛ0 hV.le
    have := mul_le_mul_of_nonneg_left (add_le_add A1 A2) hΛV
    linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hχi0, abs_of_nonneg hχj0]
  calc χi * χj * |inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)|
      ≤ χi * χj * (Λ * (V * (Si + Sj))) := mul_le_mul_of_nonneg_left hin (mul_nonneg hχi0 hχj0)
    _ ≤ 2 * Λ * V * (ηi * ηj) := hsum
    _ = 2 * Λ * V * (ηi * ηj) := rfl

/-- `|𝒢(t)| ≤ 2 Λ V m₁(t)²`, `m₁ = Σ_{i∈A} η_i`. -/
theorem g_bound {ε H V a : ℝ} (hε : 0 < ε) (hV : 0 < V) (hH : 0 < H) (c : Phase) (A : Finset (Fin N))
    (t : ℝ) (Z : Config N) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(Z i).1 - (Z j).1‖ ≤ Λ) :
    |g_G ε H V a c A t Z| ≤ 2 * Λ * V * (∑ i ∈ A, la_chi (1 / 2) H V a c t (Z i)) ^ 2 := by
  set η : Fin N → ℝ := fun i => la_chi (1 / 2) H V a c t (Z i) with hη
  have hη0 : ∀ i, 0 ≤ η i := fun i => la_chi_nonneg _ H V a c t (Z i)
  have hterm : ∀ i ∈ A, ∀ j ∈ A.erase i,
      |la_chi 1 H V a c t (Z i) * la_chi 1 H V a c t (Z j) * inner ℝ (la_T ε ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)|
        ≤ 2 * Λ * V * (η i * η j) := by
    intro i hi j hj
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    exact g_term_bound hε hV hH c t (Z i) (Z j) Λ (hΛ i hi j (Finset.mem_of_mem_erase hj) hij)
  have h1 : |g_G ε H V a c A t Z| ≤ ∑ i ∈ A, ∑ j ∈ A.erase i,
      |la_chi 1 H V a c t (Z i) * la_chi 1 H V a c t (Z j) * inner ℝ (la_T ε ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have h2 : ∑ i ∈ A, ∑ j ∈ A.erase i,
      |la_chi 1 H V a c t (Z i) * la_chi 1 H V a c t (Z j) * inner ℝ (la_T ε ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)|
        ≤ ∑ i ∈ A, ∑ j ∈ A, 2 * Λ * V * (η i * η j) := by
    refine Finset.sum_le_sum fun i hi => ?_
    refine (Finset.sum_le_sum fun j hj => hterm i hi j hj).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i A)
      (fun j _ _ => by have := hη0 i; have := hη0 j; positivity)
  have h3 : ∑ i ∈ A, ∑ j ∈ A, 2 * Λ * V * (η i * η j) = 2 * Λ * V * (∑ i ∈ A, η i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  exact h1.trans (h2.trans h3.le)

/-- The increment of `𝒢` on `[t₁,t₂]`: `∫ 𝒢' = 𝒢(t₂) - 𝒢(t₁)`, and `|∫𝒢'| ≤ 4 Λ V M²` when the
label sums `m₁` are at most `M` at both ends. -/
theorem g_integral {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε H V a : ℝ} (hε : 0 < ε) (hH : H ≠ 0)
    (hV : V ≠ 0) (c : Phase) (A : Finset (Fin N)) {t₁ t₂ : ℝ} (hab : t₁ ≤ t₂) {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) :
    ∫ t in t₁..t₂, g_Gp ζ ε H V a c A γ f t = g_G ε H V a c A t₂ (γ t₂) - g_G ε H V a c A t₁ (γ t₁) := by
  have hcont : ContinuousOn (fun u => g_G ε H V a c A u (γ u)) (Icc t₁ t₂) := fun t ht =>
    (g_deriv hε hH hV c A hs ht).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo t₁ t₂, HasDerivAt (fun u => g_G ε H V a c A u (γ u)) (g_Gp ζ ε H V a c A γ f x) x :=
    fun x hx => (g_deriv hε hH hV c A hs (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hint : IntervalIntegrable (g_Gp ζ ε H V a c A γ f) MeasureTheory.volume t₁ t₂ :=
    (g_Gp_contOn hζ hε hH hV c A hs).intervalIntegrable_of_Icc hab
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint

/-- The bound `|∫𝒢'| ≤ 4 Λ V M²` (plan: `∫𝒢' ≤ 4ΛV(C b)²` with `M = C b`). -/
theorem g_integral_bound {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε H V a : ℝ} (hε : 0 < ε) (hH : 0 < H)
    (hV : 0 < V) (c : Phase) (A : Finset (Fin N)) {t₁ t₂ : ℝ} (hab : t₁ ≤ t₂) {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hΛ₁ : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(γ t₁ i).1 - (γ t₁ j).1‖ ≤ Λ)
    (hΛ₂ : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(γ t₂ i).1 - (γ t₂ j).1‖ ≤ Λ)
    (M : ℝ) (hM : 0 ≤ M)
    (hm₁ : ∑ i ∈ A, la_chi (1 / 2) H V a c t₁ (γ t₁ i) ≤ M)
    (hm₂ : ∑ i ∈ A, la_chi (1 / 2) H V a c t₂ (γ t₂ i) ≤ M) :
    |∫ t in t₁..t₂, g_Gp ζ ε H V a c A γ f t| ≤ 4 * Λ * V * M ^ 2 := by
  rw [g_integral hζ hε hH.ne' hV.ne' c A hab hs]
  have b₁ : |g_G ε H V a c A t₁ (γ t₁)| ≤ 2 * Λ * V * (∑ i ∈ A, la_chi (1 / 2) H V a c t₁ (γ t₁ i)) ^ 2 :=
    g_bound hε hV hH c A t₁ (γ t₁) Λ hΛ0 hΛ₁
  have b₂ : |g_G ε H V a c A t₂ (γ t₂)| ≤ 2 * Λ * V * (∑ i ∈ A, la_chi (1 / 2) H V a c t₂ (γ t₂ i)) ^ 2 :=
    g_bound hε hV hH c A t₂ (γ t₂) Λ hΛ0 hΛ₂
  have p₁ : (∑ i ∈ A, la_chi (1 / 2) H V a c t₁ (γ t₁ i)) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => la_chi_nonneg _ H V a c t₁ (γ t₁ i)) hm₁ 2
  have p₂ : (∑ i ∈ A, la_chi (1 / 2) H V a c t₂ (γ t₂ i)) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => la_chi_nonneg _ H V a c t₂ (γ t₂ i)) hm₂ 2
  have hK : 0 ≤ 2 * Λ * V := by have := hV; positivity
  have e1 := mul_le_mul_of_nonneg_left p₁ hK
  have e2 := mul_le_mul_of_nonneg_left p₂ hK
  have := abs_sub (g_G ε H V a c A t₂ (γ t₂)) (g_G ε H V a c A t₁ (γ t₁))
  nlinarith [abs_nonneg (g_G ε H V a c A t₂ (γ t₂)), abs_nonneg (g_G ε H V a c A t₁ (γ t₁))]

end ChaosF.Proofs
