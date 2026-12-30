module

public import RieszChaos.ProofsB.S5.Regularity.S5FieldJets

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB

lemma clm_eq_sum_smulRight_proj {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Pos →L[ℝ] W) :
    L = ∑ i, (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).smulRight
      (L (EuclideanSpace.single i 1)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simpa using this.symm
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

lemma norm_sum_smulRight_proj_le {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (w : Fin 3 → W) :
    ‖∑ i, (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).smulRight (w i)‖ ≤ ∑ i, ‖w i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have hc : ‖(EuclideanSpace.proj i : Pos →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using PiLp.norm_apply_le v i
  calc ‖(EuclideanSpace.proj i : Pos →L[ℝ] ℝ)‖ * ‖w i‖ ≤ 1 * ‖w i‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖w i‖ := one_mul _

lemma norm_sub_sub_fderiv_le_of_holder {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : Pos → W} {H γ η : ℝ} (hγ : 0 < γ) (hH0 : 0 ≤ H)
    (hd : Differentiable ℝ g)
    (hH : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖ ^ γ)
    (x h : Pos) (hh : ‖h‖ ≤ η) :
    ‖g (x + h) - g x - fderiv ℝ g x h‖ ≤ H * η ^ γ * ‖h‖ := by
  set f : Pos → W := fun y => g y - fderiv ℝ g x y with hf
  have hfd : ∀ y, HasFDerivAt f (fderiv ℝ g y - fderiv ℝ g x) y := fun y =>
    (hd y).hasFDerivAt.sub (fderiv ℝ g x).hasFDerivAt
  have hbd : ∀ y ∈ Metric.closedBall x η, ‖fderiv ℝ f y‖ ≤ H * η ^ γ := fun y hy => by
    rw [(hfd y).fderiv]
    refine (hH y x).trans (mul_le_mul_of_nonneg_left ?_ hH0)
    exact Real.rpow_le_rpow (norm_nonneg _) (by simpa [dist_eq_norm] using hy) hγ.le
  have hη : 0 ≤ η := (norm_nonneg _).trans hh
  have := (convex_closedBall x η).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hfd y).differentiableAt) hbd (Metric.mem_closedBall_self hη)
    (show x + h ∈ Metric.closedBall x η by simpa using hh)
  simp only [hf, map_add, add_sub_cancel_left] at this
  have e : g (x + h) - (fderiv ℝ g x x + fderiv ℝ g x h) - (g x - fderiv ℝ g x x) =
      g (x + h) - g x - fderiv ℝ g x h := by abel
  rwa [e] at this

lemma continuousOn_fderiv_of_holder {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℝ → Pos → W} {a b H γ : ℝ} (hγ : 0 < γ)
    (hc : ContinuousOn (fun p : ℝ × Pos => G p.1 p.2) (Icc a b ×ˢ univ))
    (hd : ∀ τ ∈ Icc a b, Differentiable ℝ (G τ))
    (hH : ∀ τ ∈ Icc a b, ∀ x y, ‖fderiv ℝ (G τ) x - fderiv ℝ (G τ) y‖ ≤ H * ‖x - y‖ ^ γ) :
    ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) (Icc a b ×ˢ univ) := by
  set s : Set (ℝ × Pos) := Icc a b ×ˢ univ with hs
  rcases (Icc a b).eq_empty_or_nonempty with he | ⟨τ₀, hτ₀⟩
  · simp [hs, he]
  set e : Fin 3 → Pos := fun i => EuclideanSpace.single i 1 with he_def
  have he1 : ∀ i, ‖e i‖ = 1 := fun i => by simp [e]
  have hH0 : 0 ≤ H := by
    have h := hH τ₀ hτ₀ 0 (e 0)
    rw [zero_sub, norm_neg, he1, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  set c : Fin 3 → (Pos →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i with hc_def
  set η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hη_def
  have hη0 : ∀ n, 0 < η n := fun n => by positivity
  set q : ℕ → ℝ × Pos → Fin 3 → W := fun n p i =>
    (η n)⁻¹ • (G p.1 (p.2 + η n • e i) - G p.1 p.2) with hq_def
  set Φ : ℕ → ℝ × Pos → Pos →L[ℝ] W := fun n p => ∑ i, (c i).smulRight (q n p i) with hΦ_def
  have hΦc : ∀ n, ContinuousOn (Φ n) s := fun n => by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h1 : ContinuousOn (fun p : ℝ × Pos => G p.1 (p.2 + η n • e i)) s := by
      refine hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun p hp => ⟨hp.1, mem_univ _⟩
    have h2 : ContinuousOn (fun p => q n p i) s := (h1.sub hc).const_smul _
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos W (c i)).continuous.comp_continuousOn h2
  have hpt : ∀ n, ∀ p ∈ s, ‖fderiv ℝ (G p.1) p.2 - Φ n p‖ ≤ 3 * (H * η n ^ γ) := by
    intro n p hp
    have hτ : p.1 ∈ Icc a b := hp.1
    have hrec := clm_eq_sum_smulRight_proj (fderiv ℝ (G p.1) p.2)
    have hdiff : fderiv ℝ (G p.1) p.2 - Φ n p =
        ∑ i, (c i).smulRight (fderiv ℝ (G p.1) p.2 (e i) - q n p i) := by
      conv_lhs => rw [hrec]
      refine ContinuousLinearMap.ext fun v => ?_
      simp [Φ, c, e, smul_sub, Finset.sum_sub_distrib]
    rw [hdiff]
    refine (norm_sum_smulRight_proj_le _).trans ?_
    have hi : ∀ i, ‖fderiv ℝ (G p.1) p.2 (e i) - q n p i‖ ≤ H * η n ^ γ := fun i => by
      have hT := norm_sub_sub_fderiv_le_of_holder hγ hH0 (hd _ hτ) (hH _ hτ) p.2 (η n • e i)
        (by rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos (hη0 n)])
      rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos (hη0 n), map_smul] at hT
      have e1 : fderiv ℝ (G p.1) p.2 (e i) - q n p i = -((η n)⁻¹ •
          (G p.1 (p.2 + η n • e i) - G p.1 p.2 - η n • fderiv ℝ (G p.1) p.2 (e i))) := by
        simp only [q, smul_sub, smul_smul, inv_mul_cancel₀ (hη0 n).ne', one_smul]
        abel
      rw [e1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hη0 n))]
      calc (η n)⁻¹ * ‖G p.1 (p.2 + η n • e i) - G p.1 p.2 -
              η n • fderiv ℝ (G p.1) p.2 (e i)‖
          ≤ (η n)⁻¹ * (H * η n ^ γ * η n) := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = H * η n ^ γ := by have := (hη0 n).ne'; field_simp
    calc ∑ i, ‖fderiv ℝ (G p.1) p.2 (e i) - q n p i‖ ≤ ∑ _i : Fin 3, H * η n ^ γ :=
          Finset.sum_le_sum fun i _ => hi i
      _ = 3 * (H * η n ^ γ) := by simp
  have hlim : Filter.Tendsto (fun n => 3 * (H * η n ^ γ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n => η n ^ γ) Filter.atTop (nhds ((0 : ℝ) ^ γ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).rpow_const (Or.inr hγ.le)
    rw [Real.zero_rpow hγ.ne'] at h1
    simpa using (h1.const_mul H).const_mul 3
  have hU : TendstoUniformlyOn Φ (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) Filter.atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn p hp
    rw [dist_eq_norm]
    exact (hpt n p hp).trans_lt hn
  exact hU.continuousOn (Filter.Frequently.of_forall hΦc)


lemma joint_continuous_iteratedFDeriv_rieszField
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f) :
    ∀ k : ℕ, 1 ≤ k → ContinuousOn
      (fun p : ℝ × Pos => iteratedFDeriv ℝ k (fun y : Pos => rieszField α f p.1 y) p.2)
      (profileTimeInterval T ×ˢ Set.univ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      have hcont : ContinuousOn (fun p : ℝ × Pos => rieszFieldDeriv α f p.1 p.2)
          (profileTimeInterval T ×ˢ Set.univ) :=
        rieszFieldDeriv_continuousOn (f := f) hα (hf.toBaseProfile.toC2)
      have hcont' : ContinuousOn (fun p : ℝ × Pos =>
          (continuousMultilinearCurryFin1 ℝ Pos Pos).symm (rieszFieldDeriv α f p.1 p.2))
          (profileTimeInterval T ×ˢ Set.univ) :=
        (continuousMultilinearCurryFin1 ℝ Pos Pos).symm.continuous.comp_continuousOn hcont
      refine hcont'.congr ?_
      intro p hp
      have hderiv : fderiv ℝ (fun y : Pos => rieszField α f p.1 y) p.2 =
          rieszFieldDeriv α f p.1 p.2 :=
        (rieszField_hasFDerivAt hα (hf.toBaseProfile.toC2) hp.1 p.2).fderiv
      change iteratedFDeriv ℝ 1 (fun y : Pos => rieszField α f p.1 y) p.2 =
        (continuousMultilinearCurryFin1 ℝ Pos Pos).symm (rieszFieldDeriv α f p.1 p.2)
      rw [← hderiv]
      ext m
      simp [iteratedFDeriv_one_apply]
    · have hkpos : 1 ≤ k := by omega
      let Wk := ContinuousMultilinearMap ℝ (fun _ : Fin k => Pos) Pos
      let G : ℝ → Pos → Wk := fun t x =>
        iteratedFDeriv ℝ k (fun y : Pos => rieszField α f t y) x
      have hc : ContinuousOn (fun p : ℝ × Pos => G p.1 p.2)
          (profileTimeInterval T ×ˢ Set.univ) := ih hkpos
      have hd : ∀ t ∈ profileTimeInterval T, Differentiable ℝ (G t) := by
        intro t ht
        have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
            (fun y : Pos => rieszField α f t y) :=
          contDiff_rieszField hα hf ht (k + 1)
        exact hcd.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
      obtain ⟨K2, hK20, hK2⟩ := exists_rieszFieldIter_bound hα hf (k + 2)
      have hH : ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
          ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K2 * ‖x - y‖ ^ (1 : ℝ) := by
        intro t ht x y
        let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Pos) Pos
        have hfdx : fderiv ℝ (G t) x =
            e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) x) := by
          have h := fderiv_iteratedFDeriv (𝕜 := ℝ) (f := fun z : Pos => rieszField α f t z) (n := k)
          exact congrFun h x
        have hfdy : fderiv ℝ (G t) y =
            e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) y) := by
          have h := fderiv_iteratedFDeriv (𝕜 := ℝ) (f := fun z : Pos => rieszField α f t z) (n := k)
          exact congrFun h y
        rw [hfdx, hfdy]
        have hsub : e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) x) -
            e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) y) =
            e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) x -
              iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) y) :=
          (e.map_sub _ _).symm
        rw [hsub, e.norm_map]
        have hcd2 : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞)
            (fun z : Pos => rieszField α f t z) :=
          contDiff_rieszField hα hf ht (k + 2)
        let e' := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => Pos) Pos
        let F : Pos → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Pos) Pos :=
          fun z => iteratedFDeriv ℝ (k + 1) (fun w : Pos => rieszField α f t w) z
        have hFdiff : ∀ z ∈ (Set.univ : Set Pos), DifferentiableAt ℝ F z := by
          intro z _
          exact (hcd2.differentiable_iteratedFDeriv (m := k + 1)
            (by exact_mod_cast Nat.lt_succ_self (k + 1))).differentiableAt
        have hFbound : ∀ z ∈ (Set.univ : Set Pos), ‖fderiv ℝ F z‖ ≤ K2 := by
          intro z _
          have hder := fderiv_iteratedFDeriv (𝕜 := ℝ)
            (f := fun w : Pos => rieszField α f t w) (n := k + 1)
          have hval : fderiv ℝ F z =
              e' (iteratedFDeriv ℝ (k + 2) (fun w : Pos => rieszField α f t w) z) :=
            congrFun hder z
          rw [hval, e'.norm_map]
          exact hK2 t ht z
        have hlip := (convex_univ : Convex ℝ (Set.univ : Set Pos)).norm_image_sub_le_of_norm_fderiv_le
          hFdiff hFbound (Set.mem_univ x) (Set.mem_univ y)
        have hnorm : ‖F y - F x‖ ≤ K2 * ‖y - x‖ := hlip
        have hswap : ‖F x - F y‖ = ‖F y - F x‖ := by rw [norm_sub_rev]
        have hxy : ‖y - x‖ = ‖x - y‖ := by rw [norm_sub_rev]
        rw [Real.rpow_one]
        simpa [F, Wk, hswap, hxy] using hnorm
      have hcontder := continuousOn_fderiv_of_holder (G := G) (a := 0) (b := T + 1)
        (H := K2) (γ := 1) one_pos hc hd hH
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Pos) Pos
      have hcont' : ContinuousOn (fun p : ℝ × Pos => e.symm (fderiv ℝ (G p.1) p.2))
          (profileTimeInterval T ×ˢ Set.univ) :=
        e.symm.continuous.comp_continuousOn hcontder
      refine hcont'.congr ?_
      intro p hp
      have hfd : fderiv ℝ (G p.1) p.2 =
          e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f p.1 z) p.2) := by
        have h := fderiv_iteratedFDeriv (𝕜 := ℝ)
          (f := fun z : Pos => rieszField α f p.1 z) (n := k)
        exact congrFun h p.2
      change iteratedFDeriv ℝ (k + 1) (fun y : Pos => rieszField α f p.1 y) p.2 =
        e.symm (fderiv ℝ (G p.1) p.2)
      rw [hfd]
      exact (e.symm_apply_apply _).symm

end RieszChaos
