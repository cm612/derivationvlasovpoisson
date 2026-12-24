module

public import ChaosF.Section3.GroupsDefs

/-! # Part F, Section 3: one-mark meeting bound (proof of `meet_probability`) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

open ChaosF S3

/-- The field `(w, x) ↦ (w.2, E f u w.1)` is Lipschitz, uniformly in the time `u` of the padded window. -/
lemma sp_field_lip (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f) (u : ℝ)
    (hu : u ∈ paddedWindow T pad) (K : NNReal) (hK : (K : ℝ) = max 1 Cf) :
    LipschitzOnWith K (fun w : Phase => (w.2, RepulsiveChaos.E f u w.1)) univ := by
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [hK, Prod.dist_eq]
  have hfst : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hsnd : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  apply max_le
  · exact hsnd.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
  · have h2 := RepulsiveChaos.repulsive_field_lipschitz hf.toRepulsive hu x.1 y.1
    rw [dist_eq_norm]
    have h4 : Cf * ‖x.1 - y.1‖ ≤ max 1 Cf * dist x y :=
      calc Cf * ‖x.1 - y.1‖ ≤ max 1 Cf * ‖x.1 - y.1‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ ≤ max 1 Cf * dist x y := by
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left hfst (le_trans zero_le_one (le_max_left _ _))
    exact le_trans h2 h4

/-- Two reference flows of one datum agree on the window `[-pad/2, T+pad/2]` (ODE uniqueness). -/
lemma sp_flow_eq (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ ψ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hψ : ReferenceFlow T pad f ψ)
    (hpad : 0 < pad) (hT : 0 < T) (t : ℝ) (ht : t ∈ Ioo (-pad / 2) (T + pad / 2)) (z : Phase)
    (s : ℝ) (hs : s ∈ Icc (-pad / 2) (T + pad / 2)) : φ s t z = ψ s t z := by
  have hsub : Icc (-pad / 2) (T + pad / 2) ⊆ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hwin : t ∈ paddedWindow T pad := hsub (Ioo_subset_Icc_self ht)
  let K : NNReal := Real.toNNReal (max 1 Cf)
  have hK : (K : ℝ) = max 1 Cf := Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))
  have hdφ : ∀ u ∈ Icc (-pad / 2) (T + pad / 2),
      HasDerivAt (fun v => φ v t z) ((φ u t z).2, RepulsiveChaos.E f u (φ u t z).1) u :=
    fun u hu => hφ.deriv t hwin u (hsub hu) z
  have hdψ : ∀ u ∈ Icc (-pad / 2) (T + pad / 2),
      HasDerivAt (fun v => ψ v t z) ((ψ u t z).2, RepulsiveChaos.E f u (ψ u t z).1) u :=
    fun u hu => hψ.deriv t hwin u (hsub hu) z
  have key := ODE_solution_unique_of_mem_Icc (v := fun u (w : Phase) => (w.2, RepulsiveChaos.E f u w.1))
    (s := fun _ => univ) (K := K) (f := fun v => φ v t z) (g := fun v => ψ v t z)
    (a := -pad / 2) (b := T + pad / 2) (t₀ := t)
    (fun u hu => sp_field_lip T pad Cf cf f hf u (hsub (Ioo_subset_Icc_self hu)) K hK)
    ht
    (fun u hu => (hdφ u hu).continuousAt.continuousWithinAt)
    (fun u hu => hdφ u (Ioo_subset_Icc_self hu))
    (fun u _ => mem_univ _)
    (fun u hu => (hdψ u hu).continuousAt.continuousWithinAt)
    (fun u hu => hdψ u (Ioo_subset_Icc_self hu))
    (fun u _ => mem_univ _)
    (by simp only [hφ.self t hwin z, hψ.self t hwin z])
  exact key hs

/-- The reference flow pushes the one-mark law forward, on the window `[-pad/2, T+pad/2]`. -/
lemma sp_flow_push (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (s : ℝ) (hs : s ∈ Icc (-pad / 2) (T + pad / 2)) (t : ℝ) (ht : t ∈ Ioo (-pad / 2) (T + pad / 2)) :
    MeasurePreserving (φ s t) volume volume ∧
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) = CoulombCutoff.initialMeasure (f s) := by
  obtain ⟨ψ, hψ, hprop⟩ := RepulsiveChaos.referenceFlow_exists hf.toRepulsive
  have hsub : Icc (-pad / 2) (T + pad / 2) ⊆ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨hmp, hmap⟩ := hprop s (hsub hs) t (hsub (Ioo_subset_Icc_self ht))
  have heq : φ s t = ψ s t := funext fun z => sp_flow_eq T pad Cf cf f hf φ ψ hφ hψ hpad hT t ht z s hs
  rw [heq]
  exact ⟨hmp, hmap⟩

/-- The density bound `0 < f ≤ Cf` on the padded window. -/
lemma sp_density_le (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (t : ℝ) (ht : t ∈ paddedWindow T pad) (z : Phase) : 0 < f t z ∧ f t z ≤ Cf := by
  have hb := hf.density_derivatives t ht z 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t ht z).le] at hb
  refine ⟨hf.positive t ht z, hb.trans ?_⟩
  have hexp : Real.exp (-cf * (‖z.1‖ + ‖z.2‖)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := hf.c_pos
    have : 0 ≤ ‖z.1‖ + ‖z.2‖ := by positivity
    nlinarith
  have := hf.C_pos
  nlinarith

/-- One-mark measure of a set under a bounded density. -/
lemma sp_init_le (g : Phase → ℝ) (Cg : ℝ) (hg : ∀ z, 0 < g z ∧ g z ≤ Cg) (S : Set Phase) :
    CoulombCutoff.initialMeasure g S ≤ ENNReal.ofReal Cg * volume S := by
  unfold CoulombCutoff.initialMeasure
  rw [withDensity_apply' , ← setLIntegral_const]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hg z).2

/-- Gronwall for the difference of two trajectories of the same field `F` (Lipschitz with constant `Cf`). -/
lemma sp_gron (Cf δ δ0 u : ℝ) (a b : ℝ → Phase) (F : ℝ → Pos → Pos) (hδ : 0 ≤ δ)
    (ha : ∀ v ∈ Icc u (u + δ), HasDerivAt a ((a v).2, F v (a v).1) v)
    (hb : ∀ v ∈ Icc u (u + δ), HasDerivAt b ((b v).2, F v (b v).1) v)
    (hF : ∀ v ∈ Icc u (u + δ), ∀ x y : Pos, ‖F v x - F v y‖ ≤ Cf * ‖x - y‖)
    (h0 : ‖a u - b u‖ ≤ δ0) :
    ∀ v ∈ Icc u (u + δ), ‖a v - b v‖ ≤ δ0 * Real.exp (max 1 Cf * δ) := by
  set K := max 1 Cf with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hg : ∀ v ∈ Icc u (u + δ), HasDerivAt (fun x => a x - b x)
      (((a v).2, F v (a v).1) - ((b v).2, F v (b v).1)) v :=
    fun v hv => (ha v hv).sub (hb v hv)
  have hbound : ∀ v ∈ Icc u (u + δ), ‖((a v).2, F v (a v).1) - ((b v).2, F v (b v).1)‖ ≤
      K * ‖a v - b v‖ := by
    intro v hv
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    simp only [Prod.norm_def] at *
    have h1 : ‖(a v).2 - (b v).2‖ ≤ ‖a v - b v‖ := by
      rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub] at *; exact le_max_right _ _
    have h2 : ‖F v (a v).1 - F v (b v).1‖ ≤ K * ‖a v - b v‖ := by
      refine (hF v hv _ _).trans ?_
      have : ‖(a v).1 - (b v).1‖ ≤ ‖a v - b v‖ := by
        rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub] at *; exact le_max_left _ _
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left this (le_trans zero_le_one hK1))
    have h3 : ‖a v - b v‖ ≤ K * ‖a v - b v‖ := le_mul_of_one_le_left (norm_nonneg _) hK1
    have h4 : ‖(a v).2 - (b v).2‖ ≤ K * ‖a v - b v‖ := h1.trans h3
    exact max_le h4 h2
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun x => a x - b x)
    (f' := fun x => ((a x).2, F x (a x).1) - ((b x).2, F x (b x).1)) (a := u) (b := u + δ)
    (K := K) (ε := 0) (δ := δ0)
    (fun v hv => (hg v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hg v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
    (by simpa using h0)
    (fun v hv => by simpa using hbound v (Ico_subset_Icc_self hv))
  intro v hv
  have := hgr v hv
  rw [gronwallBound_ε0] at this
  have hx : v - u ≤ δ := by linarith [hv.2]
  have hexp : Real.exp (K * (v - u)) ≤ Real.exp (K * δ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx (le_trans zero_le_one hK1))
  calc ‖a v - b v‖ ≤ δ0 * Real.exp (K * (v - u)) := this
    _ ≤ δ0 * Real.exp (K * δ) := mul_le_mul_of_nonneg_left hexp (le_trans (norm_nonneg _) h0)

/-- Drift of the two components of a difference of two trajectories over a short time step. -/
lemma sp_drift (Cf δ δ0 u : ℝ) (a b : ℝ → Phase) (F : ℝ → Pos → Pos) (hδ : 0 ≤ δ)
    (ha : ∀ v ∈ Icc u (u + δ), HasDerivAt a ((a v).2, F v (a v).1) v)
    (hb : ∀ v ∈ Icc u (u + δ), HasDerivAt b ((b v).2, F v (b v).1) v)
    (hF : ∀ v ∈ Icc u (u + δ), ∀ x y : Pos, ‖F v x - F v y‖ ≤ Cf * ‖x - y‖)
    (h0 : ‖a u - b u‖ ≤ δ0) (v : ℝ) (hv : v ∈ Icc u (u + δ)) :
    ‖((a v).1 - (b v).1) - ((a u).1 - (b u).1)‖ ≤ δ0 * Real.exp (max 1 Cf * δ) * δ ∧
    ‖((a v).2 - (b v).2) - ((a u).2 - (b u).2)‖ ≤
      max 1 Cf * (δ0 * Real.exp (max 1 Cf * δ)) * δ := by
  set K := max 1 Cf with hKdef
  set M := δ0 * Real.exp (K * δ) with hMdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hgr := sp_gron Cf δ δ0 u a b F hδ ha hb hF h0
  have hD : ∀ x ∈ Icc u (u + δ), HasDerivAt (fun x => a x - b x)
      (((a x).2, F x (a x).1) - ((b x).2, F x (b x).1)) x :=
    fun x hx => (ha x hx).sub (hb x hx)
  have hDw : ∀ x ∈ Icc u (u + δ), HasDerivWithinAt (fun x => a x - b x)
      (((a x).2, F x (a x).1) - ((b x).2, F x (b x).1)) (Icc u (u + δ)) x :=
    fun x hx => (hD x hx).hasDerivWithinAt
  have hMx : ∀ x ∈ Icc u (u + δ), ‖a x - b x‖ ≤ M := fun x hx => hgr x hx
  have hu : u ∈ Icc u (u + δ) := ⟨le_refl _, by linarith⟩
  constructor
  · have hf : ∀ x ∈ Icc u (u + δ), HasDerivWithinAt (fun x => (a x - b x).1)
        (((a x).2 - (b x).2)) (Icc u (u + δ)) x := by
      intro x hx
      have := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (hD x hx)
      exact this.hasDerivWithinAt
    have hb' : ∀ x ∈ Icc u (u + δ), ‖(a x).2 - (b x).2‖ ≤ M := fun x hx =>
      (by
        have h1 : ‖(a x).2 - (b x).2‖ ≤ ‖a x - b x‖ := by
          rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub] at *; exact le_max_right _ _
        exact h1.trans (hMx x hx))
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb' (convex_Icc _ _) hu hv
    simp only [Prod.fst_sub] at key
    have hvu : ‖v - u‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hv.1, hv.2]
    exact key.trans (mul_le_mul_of_nonneg_left hvu (le_trans (norm_nonneg _)
      (hMx u hu)))
  · have hf : ∀ x ∈ Icc u (u + δ), HasDerivWithinAt (fun x => (a x - b x).2)
        (((a x).1 - (b x).1 : Pos) |> fun _ => (((a x).2, F x (a x).1) - ((b x).2, F x (b x).1)).2)
          (Icc u (u + δ)) x := by
      intro x hx
      have := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (hD x hx)
      exact this.hasDerivWithinAt
    have hb' : ∀ x ∈ Icc u (u + δ), ‖(((a x).2, F x (a x).1) - ((b x).2, F x (b x).1)).2‖ ≤ K * M := by
      intro x hx
      have h1 : ‖F x (a x).1 - F x (b x).1‖ ≤ K * ‖a x - b x‖ := by
        refine (hF x hx _ _).trans ?_
        have : ‖(a x).1 - (b x).1‖ ≤ ‖a x - b x‖ := by
          rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub] at *; exact le_max_left _ _
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left this (le_trans zero_le_one (le_max_left _ _)))
      have h2 : K * ‖a x - b x‖ ≤ K * M := mul_le_mul_of_nonneg_left (hMx x hx) (by linarith)
      simpa using h1.trans h2
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb' (convex_Icc _ _) hu hv
    simp only [Prod.snd_sub] at key
    have hvu : ‖v - u‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hv.1, hv.2]
    exact key.trans (mul_le_mul_of_nonneg_left hvu
      (mul_nonneg (le_trans zero_le_one hK1) (le_trans (norm_nonneg _) (hMx u hu))))

lemma sp_E_lip (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f) (s : ℝ)
    (hs : s ∈ paddedWindow T pad) (x y : Pos) :
    ‖RepulsiveChaos.E f s x - RepulsiveChaos.E f s y‖ ≤ Cf * ‖x - y‖ :=
  RepulsiveChaos.repulsive_field_lipschitz hf.toRepulsive hs x y

lemma sp_ref_deriv (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) (t₀ v : ℝ) (h0 : t₀ ∈ paddedWindow T pad)
    (hv : t₀ + v ∈ paddedWindow T pad) (z : Phase) :
    HasDerivAt (fun w => ref φ t₀ w z)
      ((ref φ t₀ v z).2, RepulsiveChaos.E f (t₀ + v) (ref φ t₀ v z).1) v := by
  have h := hφ.deriv t₀ h0 (t₀ + v) hv z
  exact h.comp_const_add t₀ v

lemma sp_exp_small (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 21) : Real.exp x ≤ 21 / 20 := by
  have h := Real.add_one_le_exp (-x)
  have hm : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp x := Real.exp_pos x
  nlinarith

lemma sp_mesh_step (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ)
    (ht₀ : t₀ ∈ paddedWindow T pad) (z z' : Phase) (u δ r V : ℝ) (hr : 0 < r) (hV : 0 < V)
    (hrV : r ≤ V) (hδ0 : 0 ≤ δ) (hδ1 : δ * (21 * V) ≤ r) (hδ2 : δ * (21 * max 1 Cf) ≤ 1)
    (hW : ∀ w ∈ Icc u (u + δ), t₀ + w ∈ paddedWindow T pad)
    (hu1 : ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ 10 * r)
    (hu2 : ‖(ref φ t₀ u z).2 - (ref φ t₀ u z').2‖ ≤ 20 * V) (v : ℝ) (hv : v ∈ Icc u (u + δ)) :
    ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ 11 * r ∧
      ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ 21 * V := by
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hK0 : 0 ≤ max 1 Cf := by linarith
  have hsub : ∀ w ∈ Icc u (u + δ), ∀ x y : Pos,
      ‖RepulsiveChaos.E f (t₀ + w) x - RepulsiveChaos.E f (t₀ + w) y‖ ≤ Cf * ‖x - y‖ :=
    fun w hw x y => sp_E_lip T pad Cf cf f hf (t₀ + w) (hW w hw) x y
  have ha : ∀ w ∈ Icc u (u + δ), HasDerivAt (fun w' => ref φ t₀ w' z)
      ((ref φ t₀ w z).2, RepulsiveChaos.E f (t₀ + w) (ref φ t₀ w z).1) w :=
    fun w hw => sp_ref_deriv T pad f φ hφ t₀ w ht₀ (hW w hw) z
  have hb : ∀ w ∈ Icc u (u + δ), HasDerivAt (fun w' => ref φ t₀ w' z')
      ((ref φ t₀ w z').2, RepulsiveChaos.E f (t₀ + w) (ref φ t₀ w z').1) w :=
    fun w hw => sp_ref_deriv T pad f φ hφ t₀ w ht₀ (hW w hw) z'
  have h0 : ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 20 * V := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have : ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ 20 * V := by linarith
      simpa [Prod.fst_sub] using this
    · simpa [Prod.snd_sub] using hu2
  have hgr := sp_gron Cf δ (20 * V) u (fun w => ref φ t₀ w z) (fun w => ref φ t₀ w z')
    (fun w => RepulsiveChaos.E f (t₀ + w)) hδ0 ha hb hsub h0
  have hKδ : max 1 Cf * δ ≤ 1 / 21 := by
    linarith [hδ2, show δ * (21 * max 1 Cf) = 21 * (max 1 Cf * δ) by ring]
  have hexp := sp_exp_small (max 1 Cf * δ) (mul_nonneg hK0 hδ0) hKδ
  have hM : 20 * V * Real.exp (max 1 Cf * δ) ≤ 21 * V := by
    nlinarith
  obtain ⟨d1, d2⟩ := sp_drift Cf δ (20 * V) u (fun w => ref φ t₀ w z) (fun w => ref φ t₀ w z')
    (fun w => RepulsiveChaos.E f (t₀ + w)) hδ0 ha hb hsub h0 v hv
  have hMδ : 20 * V * Real.exp (max 1 Cf * δ) * δ ≤ 21 * V * δ :=
    mul_le_mul_of_nonneg_right hM hδ0
  have hvel : max 1 Cf * (20 * V * Real.exp (max 1 Cf * δ)) * δ ≤ V := by
    have h21 : max 1 Cf * (20 * V * Real.exp (max 1 Cf * δ)) * δ ≤ max 1 Cf * (21 * V) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hK0) hδ0
    have hh := mul_le_mul_of_nonneg_left hδ2 hV.le
    nlinarith [hh, h21]
  have tri : ∀ p q : Pos, ‖p‖ ≤ ‖p - q‖ + ‖q‖ := fun p q => by
    have := norm_add_le (p - q) q
    rwa [sub_add_cancel] at this
  constructor
  · have t1 := tri ((ref φ t₀ v z).1 - (ref φ t₀ v z').1)
      ((ref φ t₀ u z).1 - (ref φ t₀ u z').1)
    have d1' : ‖((ref φ t₀ v z).1 - (ref φ t₀ v z').1) - ((ref φ t₀ u z).1 - (ref φ t₀ u z').1)‖ ≤ r := by
      refine d1.trans ?_
      linarith
    linarith
  · have t1 := tri ((ref φ t₀ v z).2 - (ref φ t₀ v z').2)
      ((ref φ t₀ u z).2 - (ref φ t₀ u z').2)
    linarith

lemma sp_cont (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (s t : ℝ) (hs : s ∈ paddedWindow T pad)
    (ht : t ∈ paddedWindow T pad) : Continuous (φ s t) := by
  have hc := hφ.joint_continuous
  have hmaps : ∀ z : Phase, (s, t, z) ∈ paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z => ⟨hs, ht, mem_univ z⟩
  exact hc.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id)) hmaps

/-- The volume constant of the unit ball of the position space. -/
noncomputable def sp_C0 : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal

lemma sp_C0_nonneg : 0 ≤ sp_C0 := ENNReal.toReal_nonneg

lemma sp_ball_ofReal : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal sp_C0 := by
  unfold sp_C0
  rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma sp_vol_box (c : Phase) (ρ1 ρ2 : ℝ) (h1 : 0 ≤ ρ1) (h2 : 0 ≤ ρ2) :
    volume (Metric.closedBall c.1 ρ1 ×ˢ Metric.closedBall c.2 ρ2) =
      ENNReal.ofReal (sp_C0 * ρ1 ^ 3) * ENNReal.ofReal (sp_C0 * ρ2 ^ 3) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  rw [Measure.addHaar_closedBall _ c.1 h1, Measure.addHaar_closedBall _ c.2 h2,
    finrank_euclideanSpace_fin, sp_ball_ofReal]
  rw [ENNReal.ofReal_mul sp_C0_nonneg, ENNReal.ofReal_mul sp_C0_nonneg]
  ring

lemma sp_box (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (v : ℝ) (hv : t₀ + v ∈ Icc (-pad / 2) (T + pad / 2))
    (z' : Phase) (ρ1 ρ2 : ℝ) (h1 : 0 ≤ ρ1) (h2 : 0 ≤ ρ2) :
    CoulombCutoff.initialMeasure (f t₀)
        {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ ρ1 ∧ ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ ρ2}
      ≤ ENNReal.ofReal (Cf * ((sp_C0 * ρ1 ^ 3) * (sp_C0 * ρ2 ^ 3))) := by
  have hwin : ∀ w ∈ Icc (-pad / 2) (T + pad / 2), w ∈ paddedWindow T pad :=
    fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have ht0' : t₀ ∈ Ioo (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain ⟨_, hmap⟩ := sp_flow_push T pad Cf cf f hf φ hφ hpad hT (t₀ + v) hv t₀ ht0'
  have hcont : Continuous (φ (t₀ + v) t₀) :=
    sp_cont T pad f φ hφ (t₀ + v) t₀ (hwin _ hv) (hwin _ (Ioo_subset_Icc_self ht0'))
  have hmeas : AEMeasurable (φ (t₀ + v) t₀) (CoulombCutoff.initialMeasure (f t₀)) :=
    hcont.measurable.aemeasurable
  set B := Metric.closedBall (ref φ t₀ v z').1 ρ1 ×ˢ Metric.closedBall (ref φ t₀ v z').2 ρ2 with hB
  have hS : {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ ρ1 ∧
      ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ ρ2} ⊆ (φ (t₀ + v) t₀) ⁻¹' B := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have ha : 0 ≤ sp_C0 * ρ1 ^ 3 := mul_nonneg sp_C0_nonneg (pow_nonneg h1 3)
  calc CoulombCutoff.initialMeasure (f t₀)
        {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ ρ1 ∧ ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ ρ2}
      ≤ CoulombCutoff.initialMeasure (f t₀) ((φ (t₀ + v) t₀) ⁻¹' B) := measure_mono hS
    _ ≤ (CoulombCutoff.initialMeasure (f t₀)).map (φ (t₀ + v) t₀) B :=
        Measure.le_map_apply hmeas B
    _ = CoulombCutoff.initialMeasure (f (t₀ + v)) B := by rw [hmap]
    _ ≤ ENNReal.ofReal Cf * volume B :=
        sp_init_le (f (t₀ + v)) Cf (fun z => sp_density_le T pad Cf cf f hf (t₀ + v) (hwin _ hv) z) B
    _ = ENNReal.ofReal Cf * (ENNReal.ofReal (sp_C0 * ρ1 ^ 3) * ENNReal.ofReal (sp_C0 * ρ2 ^ 3)) := by
        rw [hB, sp_vol_box _ ρ1 ρ2 h1 h2]
    _ = ENNReal.ofReal (Cf * ((sp_C0 * ρ1 ^ 3) * (sp_C0 * ρ2 ^ 3))) := by
        rw [ENNReal.ofReal_mul hCf, ENNReal.ofReal_mul ha]

lemma sp_final_real (s r V δ K Q : ℝ) (n : ℕ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hr : 0 < r)
    (hV : 0 < V) (hrs : r ≤ V * s) (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hδpos : 0 < δ)
    (hδdef : δ = min (r / (21 * V)) (1 / (21 * K))) (hn : (n : ℝ) + 1 ≤ 2 * s / δ + 2) :
    ((n : ℝ) + 1) * (Q * (r ^ 3 * V ^ 3)) ≤ Q * (44 + 42 * K) * (s * (r ^ 2 * V ^ 4)) := by
  have hK0 : 0 < K := by linarith
  have hinv : 1 / δ ≤ 21 * V / r + 21 * K := by
    rw [hδdef]
    rcases min_choice (r / (21 * V)) (1 / (21 * K)) with h | h <;> rw [h]
    · rw [one_div_div]
      have : 0 ≤ 21 * K := by linarith
      linarith [show 0 ≤ 21 * V / r * 0 from by simp]
    · rw [one_div_one_div]
      have : 0 ≤ 21 * V / r := by positivity
      linarith
  have h2 : (n : ℝ) + 1 ≤ 2 * s * (21 * V / r + 21 * K) + 2 := by
    have e : 2 * s / δ = 2 * s * (1 / δ) := by ring
    have : 2 * s * (1 / δ) ≤ 2 * s * (21 * V / r + 21 * K) :=
      mul_le_mul_of_nonneg_left hinv (by linarith)
    linarith
  set A := r ^ 2 * V ^ 4 with hA
  set B := r ^ 3 * V ^ 3 with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have h3 : B ≤ s * A := by
    have := mul_le_mul_of_nonneg_left hrs (by positivity : (0 : ℝ) ≤ r ^ 2 * V ^ 3)
    rw [hB, hA]; nlinarith [this]
  have h4 : ((n : ℝ) + 1) * B ≤ (2 * s * (21 * V / r + 21 * K) + 2) * B :=
    mul_le_mul_of_nonneg_right h2 hB0
  have h5 : 2 * s * (21 * V / r) * B = 42 * A * s := by
    rw [hA, hB]; field_simp; ring
  have hsB : s * B ≤ s * (s * A) := mul_le_mul_of_nonneg_left h3 hs0.le
  have hss : s * (s * A) ≤ s * A := mul_le_of_le_one_left (mul_nonneg hs0.le hA0) hs1
  have hKsB : K * (s * B) ≤ K * (s * A) := mul_le_mul_of_nonneg_left (hsB.trans hss) (by linarith)
  have h6 : 2 * B ≤ 2 * (s * A) := by linarith
  have h7 : ((n : ℝ) + 1) * B ≤ (44 + 42 * K) * (s * A) := by
    have e : (2 * s * (21 * V / r + 21 * K) + 2) * B
        = 2 * s * (21 * V / r) * B + 42 * (K * (s * B)) + 2 * B := by ring
    rw [e] at h4
    rw [h5] at h4
    nlinarith [h4, hKsB, h6]
  calc ((n : ℝ) + 1) * (Q * B) = Q * (((n : ℝ) + 1) * B) := by ring
    _ ≤ Q * ((44 + 42 * K) * (s * A)) := mul_le_mul_of_nonneg_left h7 hQ
    _ = Q * (44 + 42 * K) * (s * (r ^ 2 * V ^ 4)) := by rw [hA]; ring

noncomputable def sp_meet_C (Cf : ℝ) : ℝ :=
  (|Cf| * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3) * (44 + 42 * max 1 |Cf|) + 1

lemma sp_absorb (K δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ (N : ℝ) ^ δ := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

lemma sp_meet_C_pos (Cf : ℝ) : 0 < sp_meet_C Cf := by
  unfold sp_meet_C
  have h1 := sp_C0_nonneg
  have h2 : 0 ≤ max 1 |Cf| := le_trans zero_le_one (le_max_left _ _)
  have h3 := abs_nonneg Cf
  have : 0 ≤ (|Cf| * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3) * (44 + 42 * max 1 |Cf|) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3 (mul_nonneg h1 h1)) (by norm_num))
      (by norm_num)) (by linarith)
  linarith

lemma sp_small_sc (pad : ℝ) (hp : 0 < pad) (N : ℕ) (hN : 1 ≤ N)
    (h : 6 / pad ≤ (N : ℝ) ^ (-eH)) : sc eH N ≤ pad / 6 := by
  unfold sc
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN)
  have hx : 0 < (N : ℝ) ^ eH := Real.rpow_pos_of_pos hN0 _
  rw [Real.rpow_neg hN0.le] at h
  have h2 : (N : ℝ) ^ eH * (6 / pad) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h hx.le
    rwa [mul_inv_cancel₀ hx.ne'] at this
  have h3 : (N : ℝ) ^ eH * 6 ≤ pad := by
    have e : (N : ℝ) ^ eH * (6 / pad) = ((N : ℝ) ^ eH * 6) / pad := by ring
    rw [e, div_le_one hp] at h2
    exact h2
  linarith

lemma sp_meet_main (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (N : ℕ) (hN : 1 ≤ N)
    (hs : sc eH N ≤ pad / 6) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (r V : ℝ) (hr : 0 < r) (hV1 : V ≤ 1)
    (hrs : r ≤ V * sc eH N) (z' : Phase) :
    markLaw f t₀ {z | Meet φ N t₀ r V z z'} ≤
      ENNReal.ofReal (sp_meet_C Cf * sc eH N * r ^ 2 * V ^ 4) := by
  have hpad : 0 < pad := hf.pad_pos
  have hT : 0 < T := hf.T_pos
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hK0 : 0 < max 1 Cf := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN)
  have hs0 : 0 < sc eH N := Real.rpow_pos_of_pos hN0 _
  have hs1 : sc eH N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num [eH, eta])
  set s := sc eH N with hsdef
  have hVpos : 0 < V := by
    by_contra h
    push_neg at h
    nlinarith
  set δ := min (r / (21 * V)) (1 / (21 * max 1 Cf)) with hδdef
  have hδpos : 0 < δ := lt_min (div_pos hr (by linarith)) (div_pos one_pos (by linarith))
  have hδ1 : δ * (21 * V) ≤ r :=
    (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
  have hδ2 : δ * (21 * max 1 Cf) ≤ 1 :=
    (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hδs : δ ≤ s := (min_le_left _ _).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith))
  set n := ⌈2 * s / δ⌉₊ with hndef
  have hwin : ∀ w : ℝ, 0 ≤ w → w ≤ 3 * s → t₀ + w ∈ Icc (-pad / 2) (T + pad / 2) :=
    fun w hw0 hw1 => ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hwinP : ∀ w : ℝ, 0 ≤ w → w ≤ 3 * s → t₀ + w ∈ paddedWindow T pad :=
    fun w hw0 hw1 => ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have ht₀p : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  unfold markLaw
  set A : ℝ → Set Phase := fun v =>
    {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ 11 * r ∧ ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ 21 * V}
    with hAdef
  have hcover : {z | Meet φ N t₀ r V z z'} ⊆ ⋃ k ∈ Finset.range (n + 1), A ((k : ℝ) * δ) := by
    intro z hz
    obtain ⟨u, ⟨hu0, hu2s⟩, hu1, hu2⟩ := hz
    have hk1 : u ≤ (⌈u / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδpos).1 (Nat.le_ceil _)
    have hk2 : (⌈u / δ⌉₊ : ℝ) * δ < u + δ := by
      have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hu0 hδpos.le)) hδpos
      rwa [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at h
    have hkn : ⌈u / δ⌉₊ ≤ n :=
      Nat.ceil_mono (div_le_div_of_nonneg_right hu2s hδpos.le)
    refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hkn)) ?_
    have hv : (⌈u / δ⌉₊ : ℝ) * δ ∈ Icc u (u + δ) := ⟨hk1, hk2.le⟩
    have hW : ∀ w ∈ Icc u (u + δ), t₀ + w ∈ paddedWindow T pad :=
      fun w hw => hwinP w (le_trans hu0 hw.1) (by linarith [hw.2])
    obtain ⟨b1, b2⟩ := sp_mesh_step T pad Cf cf f hf φ hφ t₀ ht₀p z z' u δ r V
      hr hVpos (hrs.trans (mul_le_of_le_one_right hVpos.le hs1)) hδpos.le hδ1 hδ2 hW hu1 hu2 _ hv
    exact ⟨b1, b2⟩
  have hnδ : (n : ℝ) * δ ≤ 2 * s + δ := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * s / δ from div_nonneg (by linarith) hδpos.le)
    have h := mul_le_mul_of_nonneg_right (le_of_lt hc) hδpos.le
    rw [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at h
    linarith
  have hkδ : ∀ k ∈ Finset.range (n + 1), t₀ + (k : ℝ) * δ ∈ Icc (-pad / 2) (T + pad / 2) := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by
      have := Finset.mem_range.1 hk
      exact_mod_cast Nat.lt_succ_iff.1 this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkd : (k : ℝ) * δ ≤ 3 * s := by
      have := mul_le_mul_of_nonneg_right hk' hδpos.le
      linarith
    exact hwin _ (mul_nonneg hk0 hδpos.le) hkd
  have hn : (n : ℝ) + 1 ≤ 2 * s / δ + 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * s / δ from div_nonneg (by linarith) hδpos.le)
    linarith
  have key := sp_final_real s r V δ (max 1 Cf) (Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3) n hs0 hs1 hr
    hVpos hrs hK1 (mul_nonneg (mul_nonneg (mul_nonneg hCf (mul_nonneg sp_C0_nonneg sp_C0_nonneg)) (by norm_num))
      (by norm_num)) hδpos hδdef hn
  have hX : ∀ k : ℕ, Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3)) =
      Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3 * (r ^ 3 * V ^ 3) := fun k => by ring
  have hfinal : ((n : ℝ) + 1) * (Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3))) ≤
      sp_meet_C Cf * s * r ^ 2 * V ^ 4 := by
    rw [sp_meet_C, abs_of_nonneg hCf]
    have e : ((n : ℝ) + 1) * (Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3)))
        = ((n : ℝ) + 1) * (Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3 * (r ^ 3 * V ^ 3)) := by ring
    have e2 : (Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3 * (44 + 42 * max 1 Cf) + 1) * s * r ^ 2 * V ^ 4
        = Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3 * (44 + 42 * max 1 Cf) * (s * (r ^ 2 * V ^ 4))
          + s * (r ^ 2 * V ^ 4) := by ring
    rw [e, e2]
    have hpos : 0 ≤ s * (r ^ 2 * V ^ 4) := mul_nonneg hs0.le (by positivity)
    linarith [key]
  calc CoulombCutoff.initialMeasure (f t₀) {z | Meet φ N t₀ r V z z'}
      ≤ CoulombCutoff.initialMeasure (f t₀) (⋃ k ∈ Finset.range (n + 1), A ((k : ℝ) * δ)) :=
        measure_mono hcover
    _ ≤ ∑ k ∈ Finset.range (n + 1), CoulombCutoff.initialMeasure (f t₀) (A ((k : ℝ) * δ)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal
          (Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3))) :=
        Finset.sum_le_sum fun k hk =>
          sp_box T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ ((k : ℝ) * δ) (hkδ k hk) z' (11 * r) (21 * V)
            (by linarith) (by linarith)
    _ = ENNReal.ofReal (((n : ℝ) + 1) * (Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring
    _ ≤ ENNReal.ofReal (sp_meet_C Cf * s * r ^ 2 * V ^ 4) := ENNReal.ofReal_le_ofReal hfinal

theorem meet_probability_proof (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ r V : ℝ, 0 < r → V ≤ 1 → r ≤ V * sc eH N → ∀ z' : Phase,
        markLaw f t₀ {z | Meet φ N t₀ r V z z'} ≤ ENNReal.ofReal (C * sc eH N * r ^ 2 * V ^ 4) := by
  refine ⟨sp_meet_C Cf, sp_meet_C_pos Cf, ?_⟩
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, fun f hf => absurd hf.pad_pos (not_lt.2 hp)⟩
  · have hneg : 0 < -eH := by norm_num [eH, eta]
    obtain ⟨N₁, hN₁⟩ := sp_absorb (6 / pad) (-eH) hneg
    refine ⟨max N₁ 1, fun f hf φ hφ N hN t₀ ht₀ r V hr hV1 hrs z' => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hs : sc eH N ≤ pad / 6 := sp_small_sc pad hp N hN1 (hN₁ N hNN)
    exact sp_meet_main T pad Cf cf f hf φ hφ N hN1 hs t₀ ht₀ r V hr hV1 hrs z'

end ChaosF.Proofs

end
