module
public import RepulsiveChaos.Likelihood.Outer.ExteriorScore
public import RepulsiveChaos.Final.Proofs.Elementary

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

theorem transportsReference_exists {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ := by
  obtain ⟨φ,hφ,hm⟩ := referenceFlow_exists hf
  exact ⟨φ,hφ,fun t ht s hs => (hm s hs t ht).2⟩

theorem scoreSum_core_split {T pad Cd cd δ σ : ℝ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1) {t : ℝ} (ht : t ∈ paddedWindow T pad) (Z : Config N) :
    scoreSum f (coreForce (coreRadius δ N) σ) t Z =
      scoreSum f (nearForce χ δ σ N) t Z +
        scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) t Z := by
  have hε := coreRadius_pos hN δ
  let K := coreForce (coreRadius δ N) σ
  let L := nearForce χ δ σ N
  let M := ((coreRadius δ N)^2)⁻¹
  have hM : 0 ≤ M := by unfold M; positivity
  have hKc : Continuous K := (coreForce_bound hε hσ hσ').1
  have hKo (x : Pos) : K (-x) = -K x := coreForce_odd _ _ x
  have hKb (x : Pos) : ‖K x‖ ≤ M := core_norm_le_eps hε hσ hσ' x
  have hLc : Continuous L := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hKc
  have hLo (x : Pos) : L (-x) = -L x := by
    unfold L nearForce radialForce
    rw [norm_neg,coreForce_odd,smul_neg]
  have hLb (x : Pos) : ‖L x‖ ≤ M := by
    unfold L nearForce radialForce
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans (hKb x)
  have hDo (x : Pos) : K (-x)-L (-x) = -(K x-L x) := by rw [hKo,hLo]; abel
  have hDb (x : Pos) : ‖K x-L x‖ ≤ M+M := (norm_sub_le _ _).trans (add_le_add (hKb x) (hLb x))
  have hh := outer_score_sum_add hf hLc (hKc.sub hLc) hLo hDo hM (add_nonneg hM hM) hLb hDb ht Z
  have he : (fun x => L x+(K-L) x) = K := by funext x; change L x+(K x-L x)=K x; abel
  rw [he] at hh
  exact hh

theorem likelihoodBad_measurable (δ σ T pad Cd cd C : ℝ) (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N) :
    MeasurableSet (likelihoodBad (N := N) δ σ T C f) := by
  obtain ⟨_,hcont,L,hLm,hLe⟩ := stop_likelihood_regular (δ:=δ) hf hN hσ hσ'
  let k := fun t : ℝ => max 0 (min T t)
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hkm (t : ℝ) : k t ∈ Icc 0 T := ⟨le_max_left _ _,max_le hf.T_pos.le (min_le_left _ _)⟩
  have hke (t : ℝ) (ht : t ∈ Icc 0 T) : k t = t := by
    unfold k; rw [min_eq_right ht.2,max_eq_right ht.1]
  let A := fun q : ℚ => {Z : Config N | C*likelihoodScale δ N < |L (k (q:ℝ),Z)|}
  have hAm (q : ℚ) : MeasurableSet (A q) := by
    apply measurableSet_lt measurable_const
    exact continuous_abs.measurable.comp (hLm.comp (measurable_const.prodMk measurable_id))
  have he : likelihoodBad (N:=N) δ σ T C f = ⋃ q : ℚ,A q := by
    ext Z
    constructor
    · rintro ⟨t,ht,hlt⟩
      by_contra hn
      have hnn (q : ℚ) : |likelihood δ σ f (k (q:ℝ)) Z| ≤ C*likelihoodScale δ N := by
        rw [← hLe _ (hkm _) Z]
        exact le_of_not_gt (fun hh => hn (mem_iUnion.mpr ⟨q,hh⟩))
      have hclosed : IsClosed {x : ℝ | |likelihood δ σ f (k x) Z| ≤ C*likelihoodScale δ N} :=
        isClosed_le (continuous_abs.comp ((hcont Z).comp_continuous hk hkm)) continuous_const
      have h : t ∈ {x : ℝ | |likelihood δ σ f (k x) Z| ≤ C*likelihoodScale δ N} :=
        Rat.denseRange_cast.induction_on t hclosed hnn
      change |likelihood δ σ f (k t) Z| ≤ C*likelihoodScale δ N at h
      rw [hke t ht] at h
      exact (not_lt_of_ge h hlt)
    · intro h
      obtain ⟨q,hq⟩ := mem_iUnion.mp h
      refine ⟨k (q:ℝ),hkm _,?_⟩
      change C*likelihoodScale δ N < |L (k (q:ℝ),Z)| at hq
      rwa [hLe _ (hkm _) Z] at hq
  rw [he]
  exact MeasurableSet.iUnion hAm

theorem likelihood_lipschitz (δ σ T pad C c : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ L0 : ℝ, 0 < L0 ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f → ∀ N : ℕ, 1 ≤ N →
      ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |likelihood δ σ f t Z-likelihood δ σ f s Z| ≤ L0*(N:ℝ)^3*|t-s| := by
  refine ⟨(|C|+1)^2,by positivity,?_⟩
  intro f hf N hN Z hZ s hs t ht
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hpow : ((coreRadius δ N)^2)⁻¹ ≤ (N:ℝ)^2 := by
    have he : ((coreRadius δ N)^2)⁻¹ = (N:ℝ)^(-((-2/3+δ)*2):ℝ) := by
      unfold coreRadius
      rw [Real.rpow_neg hN0.le ((-2/3+δ)*2),Real.rpow_mul hN0.le (-2/3+δ) 2,Real.rpow_two]
    rw [he,← Real.rpow_natCast (N:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hC0 := hf.C_pos.le
  have hcb : C*(1+C) ≤ (|C|+1)^2 := by rw [abs_of_nonneg hC0]; nlinarith
  have hder (u : ℝ) (hu : u ∈ Icc 0 T) :
      ‖likelihoodRate δ σ f u (particleFlow δ σ u Z)‖ ≤ (|C|+1)^2*(N:ℝ)^3 := by
    rw [Real.norm_eq_abs]
    have hh := likelihoodRate_norm_le hf hN hδ' hσ hσ' (stop_padded hf hu) (particleFlow δ σ u Z)
    change |likelihoodRate δ σ f u (particleFlow δ σ u Z)| ≤ _ at hh
    have h := mul_le_mul hcb hpow (inv_nonneg.2 (sq_nonneg _)) (by positivity : 0 ≤ (|C|+1)^2)
    exact hh.trans ((mul_le_mul_of_nonneg_left h hN0.le).trans_eq (by ring))
  obtain ⟨B,hB,hd⟩ := likelihood_identity δ σ T pad C c hδ hδ' hσ hσ'
  have hD := (hd f hf N hN).2.1 Z hZ
  have hseg (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
      |likelihood δ σ f y Z-likelihood δ σ f x Z| ≤ (|C|+1)^2*(N:ℝ)^3*(y-x) := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun u => likelihood δ σ f u Z) (f' := fun u => likelihoodRate δ σ f u (particleFlow δ σ u Z))
      (C := (|C|+1)^2*(N:ℝ)^3) (a:=x) (b:=y)
      (fun u hu => (hD u ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩).hasDerivWithinAt)
      (fun u hu => hder u ⟨hx.1.trans hu.1,hu.2.le.trans hy.2⟩) y ⟨hxy,le_rfl⟩
    simpa only [Real.norm_eq_abs] using hh
  rcases le_total s t with hst|hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hseg s t hs ht hst
  · rw [abs_sub_comm (likelihood δ σ f t Z) _,abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hseg t s ht hs hts

end RepulsiveChaos.FinalProofs
