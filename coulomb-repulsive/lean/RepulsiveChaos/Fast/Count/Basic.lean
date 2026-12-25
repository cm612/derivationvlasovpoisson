module
public import RepulsiveChaos.Stress.Rest.Enumeration
public import RepulsiveChaos.Stress.Chord.Weights

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.FastProofs
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- M5.1. The length bound only needs the two Lipschitz estimates from a
deep interior point to the endpoints. -/
theorem lipschitz_deep_excursion_card {r : ℝ → ℝ} {T ρ L : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hL : 0 < L)
    (hr : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |r s-r t| ≤ L*|s-t|)
    (es : Finset (ℝ × ℝ)) (hes : ∀ e ∈ es, DeepExcursion r T ρ e) :
    (es.card:ℝ)*ρ ≤ L*T := by
  have hlen1 (e : ℝ × ℝ) (he : e ∈ es) : ρ ≤ L*(e.2-e.1) := by
    rcases hes e he with ⟨ha,hab,hb,hea,heb,_,c,hc,hdeep⟩
    have h1 := hr e.1 ⟨ha,hab.le.trans hb⟩ c ⟨ha.trans hc.1.le,hc.2.le.trans hb⟩
    have h2 := hr e.2 ⟨ha.trans hab.le,hb⟩ c ⟨ha.trans hc.1.le,hc.2.le.trans hb⟩
    rw [hea,abs_of_nonneg (by linarith),abs_of_nonpos (by linarith [hc.1])] at h1
    rw [heb,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith [hc.2])] at h2
    linarith
  have hdisj : Set.PairwiseDisjoint (↑es : Set (ℝ × ℝ)) (fun e => Ioo e.1 e.2) :=
    fun e he e' he' hne => deep_excursion_disjoint (hes e he) (hes e' he') hne
  have hsubset : (⋃ e ∈ es, Ioo e.1 e.2) ⊆ Ioo 0 T := by
    intro t ht
    obtain ⟨e,ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨he,ht⟩ := Set.mem_iUnion.mp ht
    exact ⟨(hes e he).1.trans_lt ht.1, ht.2.trans_le (hes e he).2.2.1⟩
  have hm := measure_mono (μ := (volume : Measure ℝ)) hsubset
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)] at hm
  simp_rw [Real.volume_Ioo] at hm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e he => sub_nonneg.mpr (hes e he).2.1.le)] at hm
  have hlen : ∑ e ∈ es, (e.2-e.1) ≤ T :=
    (ENNReal.ofReal_le_ofReal_iff hT).mp (by simpa using hm)
  calc
    _ = ∑ _e ∈ es, ρ := by simp
    _ ≤ ∑ e ∈ es, L*(e.2-e.1) := Finset.sum_le_sum hlen1
    _ = L*∑ e ∈ es, (e.2-e.1) := by rw [Finset.mul_sum]
    _ ≤ L*T := mul_le_mul_of_nonneg_left hlen hL.le

/-- M5.2. Use the physical position derivative and the reverse triangle
inequality; the speed-scale assumption is not needed. -/
theorem scaledR_lipschitz {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    ∀ x ∈ Icc 0 (H*s), ∀ y ∈ Icc 0 (H*s),
      |scaledR a H x i j-scaledR a H y i j| ≤ 2*(p.N:ℝ)^p.D/H*|x-y| := by
  have hk : 0 ≤ (p.k:ℝ) := by positivity
  have hT := ha.valid.2.2.1
  have hv (u : ℝ) (hu : u ∈ Icc 0 p.T) (l m : Fin n) : ‖a.v u l‖ ≤ (p.N:ℝ)^p.D := by
    have h := ha.polyBound u hu l m
    have hR : 0 ≤ relR a u l m := norm_nonneg _
    linarith
  have hvel (u : ℝ) (hu : u ∈ Icc 0 p.T) : ‖relV a u i j‖ ≤ 2*(p.N:ℝ)^p.D := by
    unfold relV
    exact (norm_sub_le _ _).trans (by linarith [hv u hu i j,hv u hu j i])
  have hder (u : ℝ) (hu : u ∈ Icc 0 p.T) :
      HasDerivWithinAt (fun z => relX a z i j) (relV a u i j) (Icc 0 p.T) u := by
    have h := (ha.pos_ode i u hu).sub (ha.pos_ode j u hu)
    exact h
  have hmap (u : ℝ) (hu : u ∈ Icc 0 (H*s)) : u/H ∈ Icc 0 p.T :=
    ⟨div_nonneg hu.1 hH.le,((div_le_iff₀ hH).mpr (by nlinarith [hu.2])).trans hs.2⟩
  intro x hx y hy
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hvel
    (convex_Icc 0 p.T) (hmap y hy) (hmap x hx)
  change |‖relX a (x/H) i j‖-‖relX a (y/H) i j‖| ≤ _
  refine (abs_norm_sub_norm_le _ _).trans (h.trans_eq ?_)
  rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hH]
  ring

/-- M5.3. Finiteness and the quantitative cardinal bound, including self
labels (whose retained set is empty at positive levels). -/
theorem retained_card_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) :
    {e : ℝ × ℝ | retainedExcursion a H s rho i j e}.Finite ∧
      (({e : ℝ × ℝ | retainedExcursion a H s rho i j e}.ncard : ℕ):ℝ) ≤ 4*(p.N:ℝ)^(2*p.D) := by
  classical
  by_cases hij : i = j
  · subst j
    have he : {e : ℝ × ℝ | retainedExcursion a H s rho i i e} = ∅ := by
      ext e; constructor
      · intro he
        have hh := he.1.2.2.2.1
        simp [scaledR,relR,relX] at hh
        linarith [hrho.1]
      · intro h; exact False.elim h
    rw [he]; simp; positivity
  · obtain ⟨g,hg,heq,_,hb⟩ := StressRest.scaledR_c1_extension p a ha hH hs hij
    obtain ⟨_,_,hH1,_⟩ := hH
    have hH0 : 0 < H := by linarith
    obtain ⟨es,hes,_,hcard⟩ := deepExcursion_finite g (mul_nonneg hH0.le hs.1)
      (show 0 < rho by linarith [hrho.1]) (show 0 ≤ 2*(p.N:ℝ)^p.D/H by positivity)
      hg (fun u _ => hb u)
    have hsub : {e : ℝ × ℝ | retainedExcursion a H s rho i j e} ⊆ (↑es : Set (ℝ × ℝ)) :=
      fun e he => (hes e).mpr ((StressRest.deep_congr_interval heq e).mpr he.1)
    have hfin := es.finite_toSet.subset hsub
    refine ⟨hfin,?_⟩
    have hc := Set.ncard_le_ncard hsub es.finite_toSet
    rw [Set.ncard_coe_finset] at hc
    have hcR : (({e : ℝ × ℝ | retainedExcursion a H s rho i j e}.ncard : ℕ):ℝ) ≤ es.card := by exact_mod_cast hc
    have hsN : s ≤ (p.N:ℝ)^p.D := by
      have hk : 0 ≤ (p.k:ℝ) := by positivity
      linarith [ha.valid.2.2.2.2.2.2.2.2.2.1,hs.2]
    have he : (2*(p.N:ℝ)^p.D/H)*(H*s) = 2*(p.N:ℝ)^p.D*s := by
      field_simp
    rw [he] at hcard
    have hcard' := hcard
    have hb1 : (es.card:ℝ) ≤ 4*((p.N:ℝ)^p.D)^2 := by
      have hh := mul_le_mul_of_nonneg_left hrho.1 (show 0 ≤ (es.card:ℝ) by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hsN (show 0 ≤ 2*(p.N:ℝ)^p.D by positivity)]
    refine hcR.trans (hb1.trans_eq ?_)
    rw [← Real.rpow_two,← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    ring

/-- M5.5: the previously verified lattice bound at polynomial degree zero. -/
theorem frame_weight_sum :
    ∃ Cχ : ℝ, 0 < Cχ ∧ ∀ (F : Finset Frame) (V : Pos),
      ∑ b ∈ F, velocityWeight (V-frameVec b) ≤ Cχ := by
  obtain ⟨C,hC,h⟩ := StressChord.frame_sum 0
  refine ⟨C+1,by positivity,fun F V => ?_⟩
  have hh : ∑ b ∈ F,velocityWeight (V-frameVec b) ≤ C := by simpa using h F V
  exact hh.trans (by linarith)

/-- The normalized direction has norm at most one even outside the
physical time interval, including the zero displacement case. -/
theorem scaledN_norm_le_one {n : ℕ} (a : StressPaths n) (H t : ℝ) (i j : Fin n) :
    ‖scaledN a H t i j‖ ≤ 1 := by
  unfold scaledN relN
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (show 0 ≤ relR a (t/H) i j by exact norm_nonneg _))]
  change (relR a (t/H) i j)⁻¹ * relR a (t/H) i j ≤ 1
  by_cases h : relR a (t/H) i j = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

theorem excursionVector_norm_le_one {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H t : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    (i j : Fin n) (u : ℝ) :
    ‖excursionVector a P H t b φ i j u‖ ≤ 1 := by
  have hn := scaledN_norm_le_one a H t i j
  have hP : ‖frameP a P H t i j‖ ≤ 1 :=
    (StressChord.projection_norms P (scaledN a H t i j) 0).2.1.trans hn
  have hG := StressChord.norm_gradient_le hφ
    (chord u (frameZ a P H t b i) (frameZ a P H t b j))
  unfold excursionVector
  rw [norm_smul,Real.norm_eq_abs]
  have hi := (abs_real_inner_le_norm _ _).trans (mul_le_mul hP hG (norm_nonneg _) zero_le_one)
  exact (mul_le_mul hi hn (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- P2.1. Absolute cost bound for a single excursion, valid even outside
the physical interval because the normalized direction is never larger than one. -/
theorem excursion_cost_le :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) (H s rho : ℝ), speedScale p H → ∀ (c : FrameTests d), c.Valid →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j →
        excursionDirection a H i j e + excursionAffine a P H c i j e ≤ C₀ := by
  obtain ⟨C,hC,hframe⟩ := frame_weight_sum
  refine ⟨1+2*C,by linarith,?_⟩
  intro n d p a ha P H s rho hH c hc i j e hij
  have hn₁ := scaledN_norm_le_one a H e.1 i j
  have hn₂ := scaledN_norm_le_one a H e.2 i j
  have hdir : excursionDirection a H i j e ≤ 1 := by
    unfold excursionDirection crossNorm
    apply Real.sqrt_le_iff.mpr
    refine ⟨zero_le_one,?_⟩
    have ha : ‖scaledN a H e.1 i j‖^2 ≤ 1 := by nlinarith [norm_nonneg (scaledN a H e.1 i j)]
    have hb : ‖scaledN a H e.2 i j‖^2 ≤ 1 := by nlinarith [norm_nonneg (scaledN a H e.2 i j)]
    have hh := mul_le_mul ha hb (sq_nonneg _) zero_le_one
    nlinarith [sq_nonneg (inner ℝ (scaledN a H e.1 i j) (scaledN a H e.2 i j))]
  have hint (b : Frame) (hb : b ∈ c.frames) :
      (∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b (c.test b) i j u -
        excursionVector a P H e.1 b (c.test b) i j u‖) ≤ 2 := by
    let F : ℝ → ℝ := fun u => ‖excursionVector a P H e.2 b (c.test b) i j u -
      excursionVector a P H e.1 b (c.test b) i j u‖
    let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
    haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
    have hbound (u : ℝ) : ‖F u‖ ≤ 2 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have h2 := excursionVector_norm_le_one a P H e.2 b (c.test b) (hc b hb) i j u
      have h1 := excursionVector_norm_le_one a P H e.1 b (c.test b) (hc b hb) i j u
      exact (norm_sub_le _ _).trans (by linarith)
    have h := norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall hbound)
    have hv : μ.real univ = 1 := by simp [μ,measureReal_def,Real.volume_Icc]
    rw [hv,mul_one,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hA : excursionAffine a P H c i j e ≤ 2*C := by
    unfold excursionAffine
    calc
      _ ≤ ∑ b ∈ c.frames, frameChi a H e.1 b i * 2 := by
        apply Finset.sum_le_sum
        intro b hb
        have h1 : 0 ≤ frameChi a H e.1 b i := (StressChord.velocityWeight_facts.2.1 _).1.le
        have h2 : 0 ≤ frameChi a H e.2 b i := (StressChord.velocityWeight_facts.2.1 _).1.le
        have hi : 0 ≤ (∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b (c.test b) i j u -
          excursionVector a P H e.1 b (c.test b) i j u‖) := integral_nonneg (fun u => norm_nonneg _)
        exact mul_le_mul (min_le_left _ _) (hint b hb) hi h1
      _ = 2 * ∑ b ∈ c.frames, frameChi a H e.1 b i := by simp_rw [mul_comm _ (2:ℝ)]; rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hframe c.frames (scaledV a H e.1 i)) (by norm_num)
  linarith

end RepulsiveChaos.FastProofs
