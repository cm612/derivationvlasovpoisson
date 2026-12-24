module
public import RepulsiveChaos.Likelihood.Outer.DistinctCenter
public import RepulsiveChaos.Likelihood.Outer.DistinctSource
public import RepulsiveChaos.Likelihood.Outer.DistinctNumerical
public import RepulsiveChaos.Likelihood.Outer.NearProof

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal NNReal

set_option maxHeartbeats 1200000 in
theorem middle_distinct_test_proof (δ σ T pad Cdata cdata a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        |∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧
              (scatterS δ N)^2 < ‖(Z i).1-(Z k).1‖),
              inner ℝ (middleGrad χ δ σ N f φ t (Z i) (Z j)) (forceRow δ σ f t Z i k)|
            ≤ likelihoodScale δ N*(N:ℝ)^(-γ) := by


  by_cases hc : 0 < Cdata
  swap
  · exact ⟨1,by norm_num,0,fun f hf => False.elim (hc hf.C_pos)⟩
  obtain ⟨Cg,hCg,Kg,Ng,hg⟩ := middleGrad_bounds_proof δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨A,hA,hcenter⟩ := outer_truncated_center_bounds T pad Cdata cdata hc
  let θ := 1/6-δ/8
  have hθ : 0 < θ := by dsimp [θ]; linarith
  obtain ⟨ζ,hζ,Ntail,htail⟩ := conditional_signed_test 1 (1/20) θ (by norm_num) hθ one_pos
  obtain ⟨Nc,hNc⟩ := outer_distinct_confidence δ a ζ hδ hδ' ha hζ
  let k := a+3
  have hk : 0 < k := by dsimp [k]; linarith
  let Cs := Real.sqrt 3*(Real.sqrt (2*A*k)+2/3*A*k)+A
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  let Bv := Cs^2*(2*k+3)*Cg^2
  let Bc := 2*Cs*(k+1)*Cg
  obtain ⟨Nv,hNv⟩ := outer_log_absorb_constant Bv (1/10) (by dsimp [Bv]; positivity) (by norm_num) (2*Kg)
  obtain ⟨Nb,hNb⟩ := outer_log_absorb_constant Bc (1/10) (by dsimp [Bc]; positivity) (by norm_num) Kg
  obtain ⟨Nd,hNd⟩ := outer_log_absorb_constant (Cg*A) 2 (by positivity) (by norm_num) Kg
  let ζ0 := min ζ 1
  have hζ0 : 0 < ζ0 := lt_min hζ one_pos
  obtain ⟨Ne,hNe⟩ := outer_log_absorb_constant 16 ζ0 (by norm_num) hζ0 0
  refine ⟨ζ0/2,by positivity,max Ng (max Ntail (max Nc (max Nv (max Nb (max Nd Ne))))),?_⟩
  intro f hf φ hφ N hN hN2 t ht
  have hNg : Ng ≤ N := (le_max_left _ _).trans hN
  have hNtail : Ntail ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNc' : Nc ≤ N := by omega
  have hNv' : Nv ≤ N := by omega
  have hNb' : Nb ≤ N := by omega
  have hNd' : Nd ≤ N := by omega
  have hNe' : Ne ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hn : (0:ℝ)<N := by positivity
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN1
  have htW := stop_padded hf ht
  have hσ1 : σ < 1 := by linarith
  let μ := markLaw f t
  haveI : IsProbabilityMeasure μ := (markLaw_facts hf t htW).1
  let p := likelihoodScale δ N
  let q := charge N
  let τ := avgTau δ N
  let R := radiusR δ N
  let y := (scatterS δ N)^2
  let M := coreM δ N
  let s := k*p
  let η := (N:ℝ)^(-(10:ℝ))
  let L := Cg*logScale N^Kg
  let bG := L*q*τ/R^2
  let mG := L*q*τ^2
  let bΓ := (N:ℝ)*bG*mG
  let mΓ := (N:ℝ)*mG^2
  let D := Cs*p/M
  let K := (2*k+3)*L^2*τ^4
  let Gbound := 2*(k+1)*L*τ^2
  let θN := (N:ℝ)^(θ-ζ)
  have hp : 0 < p := Real.rpow_pos_of_pos hn _
  have hq : 0 < q := inv_pos.mpr hn
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hε := coreRadius_pos hN1 δ
  have hy : 0 < y := by dsimp [y,scatterS]; exact sq_pos_of_pos (Real.sqrt_pos.2 (div_pos hq hε))
  have hM : 0 < M := by dsimp [M,coreM]; exact div_pos hq (sq_pos_of_pos hε)
  have hL : 0 < L := by dsimp [L]; have := outer_logScale_one_le hN2; positivity
  have hbG : 0 < bG := by dsimp [bG]; positivity
  have hmG : 0 < mG := by dsimp [mG]; positivity
  have hbΓ : 0 < bΓ := by dsimp [bΓ]; positivity
  have hmΓ : 0 < mΓ := by dsimp [mΓ]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hGbound : 0 ≤ Gbound := by dsimp [Gbound]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hη : 0 < η := Real.rpow_pos_of_pos hn _
  have hθN : 0 < θN := Real.rpow_pos_of_pos hn _
  obtain ⟨hp1,hpM,hyτ,hy1,hp2M,hpg,hye,hs1,hs2,hτR,hgain⟩ :=
    outer_a06_scales δ hδ hδ' hN2
  obtain ⟨hqy,hεy,hqy2,hqy1,hyM,hsqrt,hvar,hcap⟩ := outer_a07_scales δ hδ hδ' hN2
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hNq : (N:ℝ)*q = 1 := mul_inv_cancel₀ hn.ne'
  obtain ⟨hsourceD,hsourceK,hcolG,hnumvar,hnumcap⟩ := outer_a07_numerical δ hδ hδ' hN2 hL.le hA.le hk.le
  obtain ⟨htailconf,hbudget⟩ := hNc N hNc' hN2
  let g := middleGrad χ δ σ N f φ t
  obtain ⟨hgm,hgb,hgrows⟩ := hg f hf φ hφ N hNg hN2 t ht
  have hgmean (z : Phase) : (∫ w, ‖g z w‖ ∂μ) ≤ mG :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)).trans (hgrows z).2.2.2
  have hgcol (z : Phase) : (∫ w, ‖g w z‖ ∂μ) ≤ mG :=
    (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans (hgrows z).2.2.2
  have hgzero (z : Phase) : ∫ w, g z w ∂μ = 0 := (hgrows z).2.1
  obtain ⟨hGram,hΓcap,hΓmean⟩ := outer_gram_bounds μ g N hgm hbG.le hmG.le hgb hgmean hgcol
  let U := outerTruncatedRow δ σ f t N y
  let Y := outerTruncatedCentered δ σ f t N y
  let m := outerTruncatedMean δ σ f t N y
  obtain ⟨hUm,hYm,hUcap,hmb,hYcap,hYzero,hYvar⟩ :=
    hcenter f hf t htW δ σ hσ hσ1 N hN2 y hy (hyτ.trans hτ1) hqy hεy
  have hdecomp (z w : Phase) : U z w = Y z w+m z := by dsimp [U,Y,m,outerTruncatedCentered]; abel
  have hvarSmall : D^2*((N:ℝ)*K) ≤ (N:ℝ)^(θ-1/20) := by
    have h := hNv N hNv' hN1
    calc
      _ ≤ Bv*logScale N^(2*Kg)*p*(N:ℝ)^(-(1/10:ℝ)) := by
        refine hnumvar.trans_eq ?_
        dsimp [Bv,L]; rw [mul_pow,← pow_mul]
        rw [show Kg*2=2*Kg by omega]
        ring
      _ = p*(Bv*logScale N^(2*Kg)*(N:ℝ)^(-(1/10:ℝ))) := by ring
      _ ≤ p*(N:ℝ)^(-(1/20:ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hp.le
        convert h using 1 <;> ring
      _ = _ := by dsimp [p,θ,likelihoodScale]; rw [← Real.rpow_add hn] <;> congr 1 <;> ring
  have hcapSmall : D*Gbound ≤ (N:ℝ)^(-(1/20:ℝ)) := by
    refine hnumcap.trans ?_
    have h := hNb N hNb' hN1
    dsimp [Bc] at h
    calc
      _ = (2*Cs*(k+1)*Cg)*logScale N^Kg*(N:ℝ)^(-(1/10:ℝ)) := by dsimp [L]; ring
      _ ≤ _ := by convert h using 1 <;> ring
  have hcapAll : ∀ σ : Fin N → Bool, ∀ Z : Config N,
      |outerColourSum (outerDistinctKernel g U Z) σ| ≤ (N:ℝ)^5 := by
    intro ξ Z
    have hLA : L*A ≤ N := by
      calc L*A = Cg*A*logScale N^Kg := by dsimp [L]; ring
        _ ≤ _ := outer_log_absorb_cap hNpos Kg (hNd N hNd' hN1)
    exact (outer_colour_cap ξ g U Z hbG.le (show 0 ≤ A*q/y^2 by positivity) hgb hUcap).trans
      (outer_a07_cap δ hδ hδ' hN2 hL.le hA.le hLA)
  let P := productLaw f t N
  haveI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ)
    infer_instance
  let Bad : (Fin N → Bool) → Set (Config N) := fun ξ =>
    {Z | ¬outerSourceGood (outerSource ξ) μ g U D K Z} ∪
      {Z | outerSourceGood (outerSource ξ) μ g U D K Z ∧ outerColumnGood g Gbound Z ∧
        θN ≤ |outerColourSum (outerDistinctKernel g U Z) ξ|}
  have hBad (ξ : Fin N → Bool) : MeasurableSet (Bad ξ) :=
    (outer_sourceGood_measurable (outerSource ξ) μ g U D K hUm hGram).compl.union
      ((outer_sourceGood_measurable (outerSource ξ) μ g U D K hUm hGram).inter
        ((outer_columnGood_measurable g Gbound hgm).inter
          (measurableSet_le measurable_const (outer_colourSum_measurable ξ g U hgm hUm).abs)))
  have hBprob (ξ : Fin N → Bool) : P (Bad ξ) ≤ ENNReal.ofReal ((7*(N:ℝ)+1)*Real.exp (-s)) := by
    have hsource := outer_source_bad_bound μ (outerSource ξ) g U Y m hYm hdecomp (D:=D) (K:=K)
      (show 0 < A*q/y^2 by positivity) (show 0 ≤ A*q^2/y by positivity)
      (show 0 ≤ A*q*y by positivity) hbΓ hmΓ.le hs.le hYcap hYvar hYzero hmb hGram hΓcap hΓmean
      (by
        have he : (N:ℝ)*(A*q*y)=A*y := by
          calc _ = (N:ℝ)*q*(A*y) := by ring
            _ = _ := by rw [hNq,one_mul]
        rw [he]
        exact hsourceD) hsourceK
    have hfibre := outer_distinct_fibre_tail hNpos μ ξ g U hgm hUm hGram hbG.le hD hK
      hgb hgzero hvarSmall hcapSmall (threshold:=θN) (prob:=Real.exp (-s))
      (fun F hF hv => by
        have h := htail N hNtail Phase (fun _ => μ) F 1 one_pos hF (by simpa using hv)
        have h' := h.trans (ENNReal.ofReal_le_ofReal (show Real.exp (-1*(N:ℝ)^(θ+ζ)) ≤ Real.exp (-s) by
          simpa [θ] using htailconf))
        simpa only [one_mul,one_pow,mul_one] using h')
    -- The above fibre test uses b=1, so write its cutoff in the same form.
    refine (measure_union_le _ _).trans ((add_le_add hsource hfibre).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  obtain ⟨Gbad,hGbad,hPbad,hfrac⟩ := outer_colour_bad_measure P Bad hBad
    (show 0 ≤ (7*(N:ℝ)+1)*Real.exp (-s) by positivity) hη hBprob
  obtain ⟨Gcol,hGcol,hPcol,hcol⟩ := outer_row_good_nonneg (N:=N) μ (fun z w => ‖g w z‖)
    (hgm.comp measurable_swap).norm hbG hmG.le hs.le
    (fun z w => ⟨norm_nonneg _,hgb w z⟩) hgcol
  let Gset := Gbad ∩ Gcol
  refine ⟨Gset,⟨hGbad.inter hGcol,?_⟩,?_⟩
  · change P Gsetᶜ ≤ ENNReal.ofReal (1*Real.exp (-a*p))
    rw [show Gsetᶜ=Gbadᶜ ∪ Gcolᶜ by simp [Gset,compl_inter]]
    refine (measure_union_le _ _).trans ((add_le_add hPbad hPcol).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_mul] using hbudget
  · intro Z hZ
    have hcol' : outerColumnGood g Gbound Z := fun j => (hcol Z hZ.2 j).trans hcolG
    have hgood (ξ : Fin N → Bool) (hξ : Z ∉ Bad ξ) :
      |outerColourSum (outerDistinctKernel g U Z) ξ| ≤ θN := by
      have hsrc : outerSourceGood (outerSource ξ) μ g U D K Z := by
        by_contra hneg; exact hξ (Or.inl hneg)
      exact le_of_lt (lt_of_not_ge (fun hle => hξ (Or.inr ⟨hsrc,hcol',hle⟩)))
    have hh := outer_colour_average_bound (outerDistinctKernel g U Z) (outer_distinct_zero g U Z)
      {ξ | Z ∈ Bad ξ} hθN.le (show 0 ≤ (N:ℝ)^5 by positivity) hη.le
      (hfrac Z hZ.1) hgood (fun ξ => hcapAll ξ Z)
    have hfinal : 8*(θN+(N:ℝ)^5*η) ≤ p*(N:ℝ)^(-(ζ0/2)) := by
      have h1 : θN ≤ p*(N:ℝ)^(-ζ0) := by
        dsimp [θN,p,likelihoodScale]
        rw [← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [θ,ζ0]; linarith [min_le_left ζ 1])
      have h2 : (N:ℝ)^5*η ≤ p*(N:ℝ)^(-ζ0) := by
        dsimp [η]
        rw [← Real.rpow_natCast (N:ℝ) 5,← Real.rpow_add hn]
        exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith [min_le_right ζ 1])).trans
          (le_mul_of_one_le_left (by positivity) hp1)
      calc
        _ ≤ 16*p*(N:ℝ)^(-ζ0) := by nlinarith only [h1,h2]
        _ ≤ _ := by
          have h := hNe N hNe' hN1
          simp only [pow_zero,mul_one] at h
          calc _ = p*(16*(N:ℝ)^(-ζ0)) := by ring
            _ ≤ _ := by rw [show -(ζ0/2) = -ζ0/2 by ring]; exact mul_le_mul_of_nonneg_left h hp.le
    have hsum : (∑ i, ∑ j, ∑ k, outerDistinctKernel g U Z i j k) =
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ y < ‖(Z i).1-(Z k).1‖),
            inner ℝ (g (Z i) (Z j)) (forceRow δ σ f t Z i k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j=i
      · subst j; simp [outerDistinctKernel]
      · rw [if_pos hji]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hli : l=i
        · simp [outerDistinctKernel,hli]
        · by_cases hlj : l=j
          · simp [outerDistinctKernel,hlj]
          · have hneq : i ≠ j ∧ i ≠ l ∧ j ≠ l := ⟨fun h => hji h.symm,fun h => hli h.symm,fun h => hlj h.symm⟩
            simp only [outerDistinctKernel,if_pos hneq,hli,hlj,not_false_eq_true,true_and]
            have h := outer_truncatedRow_eq δ σ f t y Z (fun h => hli h.symm)
            change inner ℝ (g (Z i) (Z j)) (U (Z i) (Z l)) = _
            rw [show U (Z i) (Z l) = _ from h]
            by_cases hr : y < ‖(Z i).1-(Z l).1‖ <;> simp [hr,hli,hlj]
    rw [← hsum]
    exact hh.trans hfinal

end RepulsiveChaos
