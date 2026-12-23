module
public import RepulsiveChaos.Likelihood.Identity

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- First positive likelihood hit, defaulting to T. The set contains T;
under the data conditions it is bounded below, so sInf is genuine. -/
noncomputable def stopTime {N : ℕ} (δ σ T B : ℝ) (f : ℝ → Phase → ℝ)
    (Z : Config N) : ℝ :=
  sInf ({T} ∪ {t ∈ Icc 0 T | B*likelihoodScale δ N ≤ likelihood δ σ f t Z})

def SampleGood {N : ℕ} (δ c C : ℝ) (μ : Measure (Config N))
    (G : Set (Config N)) : Prop :=
  MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (C*Real.exp (-c*likelihoodScale δ N))

/-- The closed physical interval lies strictly inside the reference window. -/
theorem stop_padded {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) : Icc 0 T ⊆ paddedWindow T pad :=
  fun _ ht => ⟨(neg_lt_zero.mpr hf.pad_pos).trans_le ht.1,
    ht.2.trans_lt (lt_add_of_pos_right T hf.pad_pos)⟩

/-- On the good set the numerator of the likelihood is exactly the initial
product density. This is also the formula used for time continuity. -/
theorem stop_likelihood_formula {N : ℕ} {δ σ T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) (t : ℝ) (Z : Config N) :
    likelihood δ σ f t Z = if Z ∈ goodInitial δ σ then
      Real.log (referenceDensity f 0 Z) -
        Real.log (referenceDensity f t (particleFlow δ σ t Z)) else 0 := by
  by_cases hz : Z ∈ goodInitial δ σ
  · simp only [likelihood,hz,ite_true]
    rw [(particleLaw_density hN hσ hσ' hf).2.2.2 t Z hz]
    rfl
  · simp [likelihood,hz]

/-- No time regularity outside the padded window is needed. Extend the
reference density by freezing both ends of the physical interval. -/
theorem stop_likelihood_regular {N : ℕ} {δ σ T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) :
    (∀ Z : Config N, likelihood δ σ f 0 Z = 0) ∧
      (∀ Z : Config N, ContinuousOn (fun t => likelihood δ σ f t Z) (Icc 0 T)) ∧
      ∃ L : ℝ × Config N → ℝ, Measurable L ∧
        ∀ t ∈ Icc 0 T, ∀ Z, L (t,Z) = likelihood δ σ f t Z := by
  have hF := particleFlow_facts (δ:=δ) hN hσ hσ'
  have hG := (goodInitial_characterize (δ:=δ) hN hσ hσ').2.1
  have hzero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hf.T_pos.le⟩
  let k : ℝ → ℝ := fun t => max 0 (min T t)
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hki : ∀ t, k t ∈ Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hf.T_pos.le (min_le_left _ _)⟩
  have hke : ∀ t ∈ Icc 0 T, k t = t := fun t ht => by
    dsimp [k]; rw [min_eq_right ht.2,max_eq_right ht.1]
  have hc : Continuous (fun p : ℝ × Phase => f (k p.1) p.2) :=
    hf.smooth.continuousOn.comp_continuous ((hk.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨stop_padded hf (hki _),mem_univ _⟩)
  have hr : Continuous (fun p : ℝ × Config N => referenceDensity f (k p.1) p.2) := by
    unfold referenceDensity
    exact continuous_finsetProd _ fun i _ => hc.comp (continuous_fst.prodMk
      ((continuous_apply i).comp continuous_snd))
  have hrpos : ∀ (p : ℝ × Config N), 0 < referenceDensity f (k p.1) p.2 :=
    fun p => Finset.prod_pos fun i _ => hf.positive _ (stop_padded hf (hki _)) _
  have hlog : Continuous (fun p : ℝ × Config N => Real.log (referenceDensity f (k p.1) p.2)) :=
    hr.log fun p => (hrpos p).ne'
  let L : ℝ × Config N → ℝ := fun p =>
    if p.2 ∈ goodInitial δ σ then Real.log (referenceDensity f 0 p.2) -
      Real.log (referenceDensity f (k p.1) (particleFlow δ σ (k p.1) p.2)) else 0
  have hLe : ∀ t ∈ Icc 0 T, ∀ Z, L (t,Z) = likelihood δ σ f t Z := by
    intro t ht Z
    rw [stop_likelihood_formula hf hN hσ hσ' t Z]
    simp [L,hke t ht]
  have hf0 : Measurable (fun Z : Config N => Real.log (referenceDensity f 0 Z)) := by
    have := hlog.measurable.comp (measurable_const.prodMk measurable_id
      : Measurable (fun Z : Config N => ((0:ℝ),Z)))
    simpa only [Function.comp_def,hke 0 hzero] using this
  have hLm : Measurable L := by
    refine Measurable.ite (measurable_snd hG) ((hf0.comp measurable_snd).sub ?_) measurable_const
    exact hlog.measurable.comp (measurable_fst.prodMk
      (hF.1.comp ((hk.measurable.comp measurable_fst).prodMk measurable_snd)))
  refine ⟨?_,?_,L,hLm,hLe⟩
  · intro Z
    rw [stop_likelihood_formula hf hN hσ hσ' 0 Z, hF.2.2.1 Z]
    split <;> simp
  · intro Z
    have hcZ : Continuous (fun t => particleFlow δ σ t Z) := by
      by_cases hz : Z ∈ goodInitial δ σ
      · exact continuous_iff_continuousAt.mpr fun t => (hF.2.1 Z hz |>.2.2 t).continuousAt
      · simpa [particleFlow,hz] using (continuous_const : Continuous (fun _ : ℝ => Z))
    have hLc : Continuous (fun t => L (t,Z)) := by
      by_cases hz : Z ∈ goodInitial δ σ
      · simp only [L,hz,ite_true]
        exact continuous_const.sub (hlog.comp (continuous_id.prodMk (hcZ.comp hk)))
      · simp only [L,hz,ite_false]
        exact continuous_const
    exact hLc.continuousOn.congr fun t ht => (hLe t ht Z).symm

/-- Elementary compact first hit: the first crossing, when it exists,
is at equality, including a hit at the right endpoint. -/
theorem compact_hit_facts {T H : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (h0 : g 0 < H) :
    let S := {T} ∪ {t ∈ Icc 0 T | H ≤ g t}
    sInf S ∈ S ∧ sInf S ∈ Icc 0 T ∧
      (∀ t ∈ Icc 0 (sInf S), g t ≤ H) ∧
      (sInf S < T → g (sInf S) = H) := by
  dsimp only
  let S : Set ℝ := {T} ∪ {t ∈ Icc 0 T | H ≤ g t}
  have hSc : IsClosed S := isClosed_singleton.union
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hsub : S ⊆ Icc 0 T := by
    intro u hu
    rcases hu with hu | hu
    · rw [mem_singleton_iff.mp hu]; exact ⟨hT,le_rfl⟩
    · exact hu.1
  have hSne : S.Nonempty := ⟨T,Or.inl rfl⟩
  have hSbdd : BddBelow S := ⟨0,fun u hu => (hsub hu).1⟩
  have hmem : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  have hi := hsub hmem
  have hlow : ∀ u ∈ S, sInf S ≤ u := fun u hu => csInf_le hSbdd hu
  have hbefore : ∀ u ∈ Ico 0 (sInf S), g u < H := by
    intro u hu
    by_contra hn
    push Not at hn
    exact (not_le.mpr hu.2) (hlow u (Or.inr ⟨⟨hu.1,hu.2.le.trans hi.2⟩,hn⟩))
  refine ⟨hmem,hi,?_,?_⟩
  · intro t ht
    apply le_of_not_gt
    intro hgt
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1
      (hg.mono (Icc_subset_Icc_right (ht.2.trans hi.2)))
      (show H ∈ Icc (g 0) (g t) from ⟨h0.le,hgt.le⟩)
    have hus : u ∈ S := Or.inr ⟨⟨hu.1,hu.2.trans (ht.2.trans hi.2)⟩,he.ge⟩
    have hu' : u = t := le_antisymm hu.2 ((hlow u hus).trans' ht.2)
    rw [hu'] at he; linarith
  · intro hs
    have hh : H ≤ g (sInf S) := by
      rcases hmem with hh | hh
      · exact False.elim (hs.ne (mem_singleton_iff.mp hh))
      · exact hh.2
    exact le_antisymm (by
      by_contra hn
      push Not at hn
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc hi.1
        (hg.mono (Icc_subset_Icc_right hi.2)) (show H ∈ Icc (g 0) (g (sInf S)) from ⟨h0.le,hn.le⟩)
      have hus : u ∈ S := Or.inr ⟨⟨hu.1,hu.2.trans hi.2⟩,he.ge⟩
      have heq : u = sInf S := le_antisymm hu.2 (hlow u hus)
      rw [heq] at he; linarith) hh

/-- F5: compact first-hit set, measurable stop and exact hit when before T.
Uses likelihood_identity (F4) and particleFlow_facts (F3). -/
theorem stopTime_facts (δ σ T pad C c B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    (N : ℕ) (hN : 1 ≤ N) :
    Measurable (stopTime (N := N) δ σ T B f) ∧
    (∀ Z : Config N, stopTime δ σ T B f Z ∈ Icc 0 T) ∧
    (∀ Z : Config N, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
      likelihood δ σ f t Z ≤ B*likelihoodScale δ N) ∧
    (∀ Z : Config N, stopTime δ σ T B f Z < T →
      likelihood δ σ f (stopTime δ σ T B f Z) Z = B*likelihoodScale δ N) := by
  obtain ⟨hzero,hcont,L,hLm,hLe⟩ := stop_likelihood_regular hf hN hσ hσ'
  have hp : 0 < likelihoodScale δ N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hH : 0 < B * likelihoodScale δ N := mul_pos hB hp
  have hh (Z : Config N) := compact_hit_facts hf.T_pos.le (hcont Z)
    (by rw [hzero Z]; exact hH)
  refine ⟨?_,fun Z => (hh Z).2.1,fun Z => (hh Z).2.2.1,fun Z => (hh Z).2.2.2⟩
  apply measurable_of_Iic
  intro r
  by_cases hrT : T ≤ r
  · convert MeasurableSet.univ (α := Config N) using 1
    ext Z; simp only [mem_preimage,mem_Iic,mem_univ,iff_true]
    exact (hh Z).2.1.2.trans hrT
  by_cases hr0 : r < 0
  · convert MeasurableSet.empty (α := Config N) using 1
    ext Z; simp only [mem_preimage,mem_Iic,mem_empty_iff_false,iff_false]
    exact not_le.mpr (hr0.trans_le (hh Z).2.1.1)
  have hr : r ∈ Icc 0 T := ⟨le_of_not_gt hr0,(lt_of_not_ge hrT).le⟩
  let Q := fun Z : Config N => ⨆ u : Icc (0:ℝ) r, (L (u.val,Z) : EReal)
  have hQ : Measurable Q := by
    have hm (u : Icc (0:ℝ) r) : Measurable (fun Z : Config N => (L (u.val,Z) : EReal)) :=
      continuous_coe_real_ereal.measurable.comp (hLm.comp (measurable_const.prodMk measurable_id))
    have hco (Z : Config N) : Continuous (fun u : Icc (0:ℝ) r => (L (u.val,Z) : EReal)) := by
      have hC := (hcont Z).mono (Icc_subset_Icc_right hr.2)
      have hb : Continuous (fun u : Icc (0:ℝ) r => likelihood δ σ f u.val Z) :=
        continuousOn_iff_continuous_domRestrict.mp hC
      exact (continuous_coe_real_ereal.comp hb).congr (fun u => by change (likelihood δ σ f u.val Z : EReal) = (L (u.val,Z) : EReal); rw [hLe _ ⟨u.property.1,u.property.2.trans hr.2⟩ Z])
    have h := measurable_iSup_of_lowerSemicontinuous hm (fun Z => (hco Z).lowerSemicontinuous)
    convert h using 1
    funext Z; simp only [Q,iSup_apply]
  have he : (stopTime (N:=N) δ σ T B f) ⁻¹' Iic r =
      {Z | ((B * likelihoodScale δ N : ℝ) : EReal) ≤ Q Z} := by
    ext Z; simp only [mem_preimage,mem_Iic,mem_ofPred_eq]
    constructor
    · intro hz
      have ht : stopTime δ σ T B f Z < T := hz.trans_lt (lt_of_not_ge hrT)
      have heq := (hh Z).2.2.2 ht
      have hts : stopTime δ σ T B f Z ∈ Icc 0 T := (hh Z).2.1
      let u : Icc (0:ℝ) r := ⟨stopTime δ σ T B f Z,hts.1,hz⟩
      have hle := le_iSup (fun v : Icc (0:ℝ) r => (L (v.val,Z) : EReal)) u
      change (L (stopTime δ σ T B f Z,Z) : EReal) ≤ Q Z at hle
      change likelihood δ σ f (stopTime δ σ T B f Z) Z = B * likelihoodScale δ N at heq
      rw [hLe _ hts Z, heq] at hle
      exact hle
    · intro hq
      obtain ⟨u,hu,humax⟩ := isCompact_Icc.exists_isMaxOn
        (show (Icc (0:ℝ) r).Nonempty from ⟨0,le_rfl,hr.1⟩)
        ((hcont Z).mono (Icc_subset_Icc_right hr.2))
      have hle : Q Z ≤ (likelihood δ σ f u Z : EReal) := by
        refine iSup_le fun v => ?_
        rw [hLe _ ⟨v.property.1,v.property.2.trans hr.2⟩ Z,EReal.coe_le_coe_iff]
        exact humax v.property
      have hhit : B*likelihoodScale δ N ≤ likelihood δ σ f u Z :=
        EReal.coe_le_coe_iff.mp (hq.trans hle)
      have hsbd : BddBelow ({T} ∪ {t ∈ Icc 0 T | B*likelihoodScale δ N ≤ likelihood δ σ f t Z}) :=
        ⟨0,fun t ht => by rcases ht with ht | ht; rw [mem_singleton_iff.mp ht]; exact hf.T_pos.le; exact ht.1.1⟩
      exact (csInf_le hsbd (Or.inr ⟨⟨hu.1,hu.2.trans hr.2⟩,hhit⟩)).trans hu.2
  rw [he]
  exact measurableSet_le measurable_const hQ


/-- F5: fixed deterministic-time change of measure, restricted to pre-stop
initial labels. F3 supplies pushforward and density, F4/F5 likelihood control. -/
theorem likelihood_transfer {δ σ T pad C c B : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : Set (Config N)) (hA : MeasurableSet A) :
    productLaw f 0 N {Z | t ≤ stopTime δ σ T B f Z ∧ particleFlow δ σ t Z ∈ A}
      ≤ ENNReal.ofReal (Real.exp (B*likelihoodScale δ N)) * productLaw f t N A := by
  have hF := particleFlow_facts (δ:=δ) hN hσ hσ'
  have hD := particleLaw_density (δ:=δ) hN hσ hσ' hf
  have hFm : Measurable (particleFlow (N:=N) δ σ t) :=
    hF.1.comp (measurable_const.prodMk measurable_id)
  have hfpos : ∀ z, 0 < f t z := hf.positive t (stop_padded hf ht)
  have hfm : Measurable (f t) := (reference_slice_smooth hf (stop_padded hf ht)).continuous.measurable
  let p := likelihoodScale δ N
  let A' : Set (Config N) := A ∩ {Z | ENNReal.ofReal (particleDensity δ σ f t Z) ≤
      ENNReal.ofReal (Real.exp (B*p)) * ∏ i, ENNReal.ofReal (f t (Z i))}
  have hAm : MeasurableSet A' := by
    refine hA.inter (measurableSet_le (ENNReal.measurable_ofReal.comp
      (hD.1.comp (measurable_const.prodMk measurable_id))) ?_)
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
  have hsub : {Z | t ≤ stopTime δ σ T B f Z ∧ particleFlow δ σ t Z ∈ A} ⊆
      (particleFlow δ σ t) ⁻¹' A' := by
    intro Z hZ
    refine ⟨hZ.2,?_⟩
    let Y := particleFlow δ σ t Z
    have hfp : 0 < referenceDensity f t Y := Finset.prod_pos fun i _ => hfpos _
    change ENNReal.ofReal (particleDensity δ σ f t Y) ≤
      ENNReal.ofReal (Real.exp (B*p)) * ∏ i, ENNReal.ofReal (f t (Y i))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hfpos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    change particleDensity δ σ f t Y ≤ Real.exp (B*p) * referenceDensity f t Y
    by_cases hz : Z ∈ goodInitial δ σ
    · have hfd : 0 < particleDensity δ σ f t Y := by
        rw [hD.2.2.2 t Z hz]; exact Finset.prod_pos fun i _ =>
          hf.positive 0 (stop_padded hf ⟨le_rfl,hf.T_pos.le⟩) _
      have hl := (stopTime_facts δ σ T pad C c B hδ hδ' hσ hσ' hB hf N hN).2.2.1 Z t
        ⟨ht.1,hZ.1⟩
      simp only [likelihood,hz,ite_true] at hl
      change Real.log (particleDensity δ σ f t Y) - Real.log (referenceDensity f t Y) ≤ B*p at hl
      apply (Real.log_le_log_iff hfd (mul_pos (Real.exp_pos _) hfp)).1
      rw [Real.log_mul (Real.exp_pos _).ne' hfp.ne',Real.log_exp]
      linarith
    · have hy : Y ∉ goodInitial δ σ := fun hy => hz ((hF.2.2.2.2.1 t Z).mp hy)
      simp only [particleDensity,hy,ite_false]
      exact (mul_pos (Real.exp_pos _) hfp).le
  have hprod : productLaw f t N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity hfm
  calc _ ≤ productLaw f 0 N ((particleFlow δ σ t) ⁻¹' A') := measure_mono hsub
    _ ≤ (particleLaw δ σ f t) A' := Measure.le_map_apply hFm.aemeasurable A'
    _ = ∫⁻ Y in A', ENNReal.ofReal (particleDensity δ σ f t Y) := by
      rw [hD.2.2.1 t,withDensity_apply _ hAm]
    _ ≤ ∫⁻ Y in A, ENNReal.ofReal (Real.exp (B*p)) * ∏ i, ENNReal.ofReal (f t (Y i)) := by
      refine (setLIntegral_mono ?_ (fun Y (hY : Y ∈ A') => hY.2)).trans
        (lintegral_mono_set inter_subset_left)
      exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
        ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hprod,withDensity_apply _ hA]


/-- A positive power of the sample size absorbs every prescribed polynomial
grid cardinality in the exponential exceptional-set estimate. -/
theorem stop_grid_absorb (δ : ℝ) (hδ' : δ ≤ 1/100) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ)^K * Real.exp (-likelihoodScale δ N) ≤ 1 := by
  let e : ℝ := 1/6 - δ/8
  have he : 0 < e := by dsimp [e]; linarith
  have h1 : Tendsto (fun N : ℕ => (N:ℝ)^e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => x ^ ((K:ℝ)/e) * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [one_mul,neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((K:ℝ)/e) 1 one_pos
  have hl : Tendsto (fun N : ℕ => (N:ℝ)^K * Real.exp (-likelihoodScale δ N)) atTop (𝓝 0) := by
    refine (h2.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : (0:ℝ) ≤ N := by positivity
    simp only [Function.comp_def,likelihoodScale]
    change ((N:ℝ)^e)^((K:ℝ)/e) * _ = _
    rw [← Real.rpow_mul hN',show e * ((K:ℝ)/e) = (K:ℝ) by field_simp,Real.rpow_natCast]
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  exact ⟨N₀,fun N hN => (hN₀ N hN).le⟩

/-- F5: transfer of polynomially many prescribed grid times, together with
an exceptional-time test. An input test A(t,Z) has failure probability e^-ap
under the product law at each deterministic t. No test at a random stop. -/
theorem transferred_tests (δ σ T pad Cdata cdata B a : ℝ) (K : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) (ha : B+3 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ times : Finset ℝ, (∀ t ∈ times, t ∈ Icc 0 T) → times.card ≤ N^K →
      ∀ A : Set (ℝ × Config N), MeasurableSet A →
      (∀ t ∈ Icc 0 T, productLaw f t N {Z | (t,Z) ∈ A} ≤
        ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N))) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        ∀ Z ∈ G,
          (∀ t ∈ times, t ≤ stopTime δ σ T B f Z →
            (t,particleFlow δ σ t Z) ∉ A) ∧
          volume {t ∈ Icc 0 (stopTime δ σ T B f Z) |
            (t,particleFlow δ σ t Z) ∈ A} ≤
              ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) := by
  obtain ⟨N₀,hN₀⟩ := stop_grid_absorb δ hδ' K
  by_cases hT : 0 < T
  · refine ⟨1+T,1,by positivity,by norm_num,N₀,?_⟩
    intro f hf N hN hN' times htimes hcard A hA hprob
    let μ := productLaw f 0 N
    let p := likelihoodScale δ N
    have hp : 0 < p := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    haveI : IsProbabilityMeasure (markLaw f 0) :=
      (markLaw_facts hf 0 (stop_padded hf ⟨le_rfl,hT.le⟩)).1
    haveI : IsProbabilityMeasure μ := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => markLaw f 0))
      infer_instance
    let S : ℝ × Config N → Prop := fun q =>
      q.1 ∈ Icc 0 T ∧ q.1 ≤ stopTime δ σ T B f q.2 ∧
        (q.1,particleFlow δ σ q.1 q.2) ∈ A
    let D : Set (ℝ × Config N) := {q | S q}
    have hstop := stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ' hB hf N (by omega)
    have hF := particleFlow_facts (δ:=δ) (show 1 ≤ N by omega) hσ hσ'
    have hDm : MeasurableSet D := by
      exact (measurable_fst isClosed_Icc.measurableSet).inter
        ((measurableSet_le measurable_fst (hstop.1.comp measurable_snd)).inter
          ((measurable_fst.prodMk hF.1) hA))
    let D₁ := fun (t : ℝ) => Prod.mk t ⁻¹' D
    let len := fun Z : Config N => volume ((fun t => (t,Z)) ⁻¹' D)
    have hlen : Measurable len := measurable_measure_prodMk_right hDm
    have hslice (t : ℝ) (ht : t ∈ Icc 0 T) :
        μ (D₁ t) ≤ ENNReal.ofReal (Real.exp (-2*p)) := by
      have hA' : MeasurableSet {Z : Config N | (t,Z) ∈ A} := measurable_prodMk_left hA
      have htr := likelihood_transfer hδ hδ' hσ hσ' hB hf (show 1 ≤ N by omega) ht _ hA'
      have he : D₁ t = {Z | t ≤ stopTime δ σ T B f Z ∧ (t,particleFlow δ σ t Z) ∈ A} := by
        ext Z; change (t ∈ Icc 0 T ∧ _) ↔ _; exact ⟨fun h => h.2,fun h => ⟨ht,h⟩⟩
      rw [he]
      refine htr.trans ?_
      calc _ ≤ ENNReal.ofReal (Real.exp (B*p)) * ENNReal.ofReal (Real.exp (-a*p)) :=
          by gcongr; exact hprob t ht
        _ = ENNReal.ofReal (Real.exp ((B-a)*p)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
          congr 2; ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
    have hlenint : ∫⁻ Z, len Z ∂μ ≤ ENNReal.ofReal (T * Real.exp (-2*p)) := by
      rw [← Measure.prod_apply_symm hDm,Measure.prod_apply hDm]
      have hb (t : ℝ) : μ (D₁ t) ≤ (Icc (0:ℝ) T).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-2*p))) t := by
        by_cases ht : t ∈ Icc 0 T
        · rw [indicator_of_mem ht]; exact hslice t ht
        · rw [indicator_of_notMem ht,show D₁ t = ∅ by ext Z; exact iff_false_intro (fun h => ht h.1),measure_empty]
      refine (lintegral_mono hb).trans_eq ?_
      rw [lintegral_indicator isClosed_Icc.measurableSet,lintegral_const,Measure.restrict_apply_univ,
        Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]
    let F := (⋃ t ∈ times, D₁ t) ∪ {Z | ENNReal.ofReal (Real.exp (-p)) < len Z}
    have hFm : MeasurableSet F :=
      (MeasurableSet.biUnion times.countable_toSet fun t _ => measurable_prodMk_left hDm).union
      (measurableSet_lt measurable_const hlen)
    have hgrid : μ (⋃ t ∈ times, D₁ t) ≤ ENNReal.ofReal (Real.exp (-p)) := by
      calc _ ≤ ∑ t ∈ times, μ (D₁ t) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _t ∈ times, ENNReal.ofReal (Real.exp (-2*p)) :=
          Finset.sum_le_sum fun t ht => hslice t (htimes t ht)
        _ = (times.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2*p)) := by simp [nsmul_eq_mul]
        _ ≤ ((N:ℕ)^K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2*p)) := by gcongr; exact_mod_cast hcard
        _ = ENNReal.ofReal ((N:ℝ)^K * Real.exp (-2*p)) := by
          rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (N:ℝ)^K)]
          simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [show -2*p = -p + -p by ring,Real.exp_add,← mul_assoc]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hN₀ N hN))
    have hbad : μ {Z | ENNReal.ofReal (Real.exp (-p)) < len Z} ≤
        ENNReal.ofReal (T*Real.exp (-p)) := by
      have he0 : ENNReal.ofReal (Real.exp (-p)) ≠ 0 := by positivity
      calc _ ≤ μ {Z | ENNReal.ofReal (Real.exp (-p)) ≤ len Z} :=
          measure_mono (fun Z hz => (show ENNReal.ofReal (Real.exp (-p)) ≤ len Z from le_of_lt hz))
        _ ≤ (∫⁻ Z, len Z ∂μ) / ENNReal.ofReal (Real.exp (-p)) :=
          meas_ge_le_lintegral_div hlen.aemeasurable he0 ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (T * Real.exp (-2*p)) / ENNReal.ofReal (Real.exp (-p)) :=
          ENNReal.div_le_div_right hlenint _
        _ = _ := by
          rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _),mul_div_assoc,
            ← Real.exp_sub,show -2*p - -p = -p by ring]
    have hFbound : μ F ≤ ENNReal.ofReal ((1+T)*Real.exp (-p)) := by
      calc _ ≤ μ (⋃ t ∈ times, D₁ t) + μ {Z | ENNReal.ofReal (Real.exp (-p)) < len Z} :=
          measure_union_le _ _
        _ ≤ ENNReal.ofReal (Real.exp (-p)) + ENNReal.ofReal (T*Real.exp (-p)) := add_le_add hgrid hbad
        _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]; congr 1; ring
    refine ⟨Fᶜ,⟨hFm.compl,?_⟩,?_⟩
    · simpa [p] using hFbound
    · intro Z hZ
      refine ⟨?_,?_⟩
      · intro t ht hst ha'
        exact hZ (Or.inl (mem_iUnion₂.mpr ⟨t,ht,⟨htimes t ht,hst,ha'⟩⟩))
      · have hle : len Z ≤ ENNReal.ofReal (Real.exp (-p)) :=
          le_of_not_gt fun hh => hZ (Or.inr hh)
        have he : {t ∈ Icc 0 (stopTime δ σ T B f Z) |
            (t,particleFlow δ σ t Z) ∈ A} = (fun t => (t,Z)) ⁻¹' D := by
          ext t; simp only [D,S,mem_ofPred_eq,mem_preimage,mem_Icc]
          constructor
          · rintro ⟨⟨ht0,hts⟩,ha'⟩
            exact ⟨⟨ht0,hts.trans (hstop.2.1 Z).2⟩,hts,ha'⟩
          · rintro ⟨⟨ht0,htT⟩,hts,ha'⟩
            exact ⟨⟨ht0,hts⟩,ha'⟩
        rw [he]; exact hle
  · refine ⟨1,1,by norm_num,by norm_num,N₀,?_⟩
    intro f hf
    exact False.elim (hT hf.T_pos)


/-- Uniform exponential phase tail of the one-mark reference measure. -/
theorem stop_mark_tail (T pad C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ t ∈ Icc 0 T, ∀ R : ℝ,
        markLaw f t {z | R < ‖z‖} ≤ ENNReal.ofReal (K * Real.exp (-(c/2)*R)) := by
  let w : Phase → ℝ := fun z => Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))
  have hw : Integrable w := phase_exp_integrable (by positivity : 0 < c/2)
  let I := ∫ z, w z
  have hI : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  let K := 1 + C*I
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro f hf t ht R
  let S : Set Phase := {z | R < ‖z‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  rw [markLaw,CoulombCutoff.initialMeasure,withDensity_apply _ hS]
  have hpt (z : Phase) (hz : z ∈ S) :
      f t z ≤ (C * Real.exp (-(c/2)*R)) * w z := by
    refine (dens_val_bound hf (stop_padded hf ht) z).trans ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have hnorm : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hR : R ≤ ‖z.1‖ + ‖z.2‖ := (le_of_lt hz).trans hnorm
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hR)]
  have hi : Integrable (fun z => (C*Real.exp (-(c/2)*R))*w z) := hw.const_mul _
  have hm : Measurable (fun z => ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*w z)) := by
    dsimp [w]; fun_prop
  calc _ ≤ (∫⁻ z in S, ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*w z)) :=
          setLIntegral_mono hm (fun z hz => ENNReal.ofReal_le_ofReal (hpt z hz))
    _ ≤ (∫⁻ z, ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*w z)) := by
      simpa only [Measure.restrict_univ] using (lintegral_mono_set (μ := volume) (f := fun z : Phase => ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*w z)) (subset_univ S))
    _ = ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*I) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => by positivity),
        integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp [K]; nlinarith [Real.exp_pos (-(c/2)*R)])

/-- Phase-tail test for every label, at deterministic time under the product law. -/
theorem stop_product_tail (T pad C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ t ∈ Icc 0 T, ∀ (N : ℕ) (R : ℝ),
        productLaw f t N {Z | ∃ i, R < ‖Z i‖} ≤
          ENNReal.ofReal ((N:ℝ)*K*Real.exp (-(c/2)*R)) := by
  obtain ⟨K,hK,hb⟩ := stop_mark_tail T pad C c hC hc
  refine ⟨K,hK,?_⟩
  intro f hf t ht N R
  let S : Set Phase := {z | R < ‖z‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t (stop_padded hf ht)).1
  have hP (i : Fin N) : productLaw f t N {Z | R < ‖Z i‖} = markLaw f t S := by
    have h := measurePreserving_eval (μ := fun _ : Fin N => markLaw f t) i
    exact h.measure_preimage hS.nullMeasurableSet
  have hset : {Z : Config N | ∃ i, R < ‖Z i‖} =
      ⋃ i ∈ (Finset.univ : Finset (Fin N)), {Z | R < ‖Z i‖} := by
    ext Z; simp
  rw [hset]
  calc _ ≤ ∑ i : Fin N, productLaw f t N {Z | R < ‖Z i‖} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (K*Real.exp (-(c/2)*R)) :=
      Finset.sum_le_sum fun i _ => (hP i).trans_le (hb f hf t ht R)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
                rw [mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ))]
                simp

/-- The actual force is bounded by the square inverse core radius; on the
allowed scale this is at most the simpler polynomial N². -/
theorem stop_force_cap {N : ℕ} {δ σ : ℝ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : σ < 1) (z : Config N) (i : Fin N) :
    ‖force δ σ z i‖ ≤ (N:ℝ)^2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  let B := (coreRadius δ N)^(-2:ℝ)
  have hB : 0 ≤ B := Real.rpow_nonneg (coreRadius_pos hN δ).le _
  have hK := (coreForce_bound (coreRadius_pos hN δ) hσ hσ').2
  have hF : ‖force δ σ z i‖ ≤ B := by
    unfold force CoulombCutoff.particleForce
    rw [norm_smul,norm_inv,Real.norm_natCast]
    have hc : ((Finset.univ.erase i).card:ℝ) ≤ N := by
      exact_mod_cast (Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a:=i)).trans_eq (by simp)
    calc _ ≤ (N:ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖coreForce (coreRadius δ N) σ ((z i).1-(z j).1)‖ :=
           mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
      _ ≤ (N:ℝ)⁻¹ * (((Finset.univ.erase i).card:ℝ)*B) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
        simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (fun (j : Fin N) (_ : j ∈ Finset.univ.erase i) => (show ‖coreForce (coreRadius δ N) σ ((z i).1-(z j).1)‖ ≤ B from hK _))
      _ ≤ (N:ℝ)⁻¹ * (N*B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hB) (inv_nonneg.mpr hn.le)
      _ = B := by field_simp
  refine hF.trans ?_
  dsimp [B,coreRadius]
  rw [← Real.rpow_mul hn.le,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith)

/-- A deterministic mesh with previous-node property, including the initial
time, and polynomial cardinality. -/
theorem stop_grid (T : ℝ) (hT : 0 ≤ T) (N : ℕ) (hN : 2 ≤ N)
    (hTN : T+1 ≤ (N:ℝ)) :
    ∃ times : Finset ℝ, (∀ t ∈ times, t ∈ Icc 0 T) ∧ times.card ≤ N^5 ∧
      0 ∈ times ∧ ∀ t ∈ Icc 0 T, ∃ s ∈ times, s ≤ t ∧ t-s ≤ 1 / (N:ℝ)^4 := by
  let D := (N:ℝ)^4
  have hD : 0 < D := by positivity
  have hD1 : 1 ≤ D := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
  let times := (Finset.range (⌊T*D⌋₊ + 1)).image (fun n : ℕ => (n:ℝ)/D)
  have hfloor : (⌊T*D⌋₊:ℝ) ≤ T*D := Nat.floor_le (by positivity)
  refine ⟨times,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
    have hn' : (n:ℝ) ≤ T*D := (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) :
      (n:ℝ) ≤ (⌊T*D⌋₊:ℝ)).trans hfloor
    exact ⟨by positivity,(div_le_iff₀ hD).mpr hn'⟩
  · refine (Finset.card_image_le).trans ?_
    rw [Finset.card_range]
    have hcap : (⌊T*D⌋₊:ℝ)+1 ≤ (N:ℝ)^5 := by
      calc _ ≤ T*D+1 := by linarith
        _ ≤ (T+1)*D := by nlinarith
        _ ≤ (N:ℝ)*D := mul_le_mul_of_nonneg_right hTN hD.le
        _ = _ := by dsimp [D]; ring
    exact_mod_cast hcap
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _),by simp⟩
  · intro t ht
    let n := ⌊t*D⌋₊
    have hn : n ≤ ⌊T*D⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right ht.2 hD.le)
    have hs : (n:ℝ)/D ≤ t := (div_le_iff₀ hD).mpr (Nat.floor_le (mul_nonneg ht.1 hD.le))
    have hlt : t*D < (n:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨(n:ℝ)/D,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),rfl⟩,hs,?_⟩
    apply (le_div_iff₀ hD).mpr
    rw [sub_mul,div_mul_cancel₀ _ hD.ne']
    linarith

/-- F5: uniform velocity/position polynomial bound for exceptional-length
integration. The sharper speed cap uses a deterministic mesh and transfer. -/
theorem preStop_path_caps (δ σ T pad Cdata cdata B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
          ∀ i, ‖(particleFlow δ σ t Z i).2‖ ≤ C*likelihoodScale δ N ∧
            ‖(particleFlow δ σ t Z i).1‖ ≤ C*(N:ℝ)^3 := by
  by_cases hT : 0 < T
  swap
  · exact ⟨1,1,by norm_num,by norm_num,0,fun f hf => False.elim (hT hf.T_pos)⟩
  by_cases hCd : 0 < Cdata
  swap
  · exact ⟨1,1,by norm_num,by norm_num,0,fun f hf => False.elim (hCd hf.C_pos)⟩
  by_cases hcd : 0 < cdata
  swap
  · exact ⟨1,1,by norm_num,by norm_num,0,fun f hf => False.elim (hcd hf.c_pos)⟩
  let a := B+4
  let L := 2*(a+1)/cdata
  have hL : 0 < L := by dsimp [L,a]; positivity
  obtain ⟨K,hK,hTail⟩ := stop_product_tail T pad Cdata cdata hCd hcd
  obtain ⟨N₁,hN₁⟩ := stop_grid_absorb δ hδ' 2
  obtain ⟨N₂,hN₂⟩ := exists_nat_ge (max K (T+1))
  obtain ⟨C₀,c₀,hC₀,hc₀,N₃,htr⟩ := transferred_tests δ σ T pad Cdata cdata B a 5
    hδ hδ' hσ hσ' hB (by dsimp [a]; linarith)
  let C := max C₀ ((L+1)*(1+T))
  refine ⟨C,c₀,lt_of_lt_of_le hC₀ (le_max_left _ _),hc₀,max N₁ (max N₂ N₃),?_⟩
  intro f hf N hN hN'
  have hN1 : 1 ≤ N := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hN₂N : N₂ ≤ N := (le_max_left N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hN)
  have hN₂NR : (N₂:ℝ) ≤ N := by exact_mod_cast hN₂N
  have hNK : K ≤ (N:ℝ) := (le_max_left _ _).trans (hN₂.trans hN₂NR)
  have hNT : T+1 ≤ (N:ℝ) := (le_max_right _ _).trans (hN₂.trans hN₂NR)
  let p := likelihoodScale δ N
  have hp1 : 1 ≤ p := Real.one_le_rpow hn1 (by linarith)
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hpN : p ≤ (N:ℝ)^3 := by
    unfold p likelihoodScale
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  obtain ⟨times,htimes,hcard,h0,hgrid⟩ := stop_grid T hT.le N hN' hNT
  let Bad : Set (Config N) := {Z | ∃ i, L*p < ‖Z i‖}
  have hBadm : MeasurableSet Bad := by
    have hEq : Bad = ⋃ i : Fin N, {Z | L*p < ‖Z i‖} := by ext Z; simp [Bad]
    rw [hEq]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).norm)
  let A : Set (ℝ × Config N) := univ ×ˢ Bad
  have hAm : MeasurableSet A := MeasurableSet.univ.prod hBadm
  have hprob (t : ℝ) (ht : t ∈ Icc 0 T) :
      productLaw f t N {Z | (t,Z) ∈ A} ≤ ENNReal.ofReal (Real.exp (-a*p)) := by
    have he : {Z | (t,Z) ∈ A} = Bad := by ext Z; simp [A]
    rw [he]
    refine (hTail f hf t ht N (L*p)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : -(cdata/2)*(L*p) = -p + -a*p := by
      dsimp [L]; field_simp; ring
    rw [hexp,Real.exp_add,← mul_assoc]
    have hNK' : (N:ℝ)*K ≤ (N:ℝ)^2 := by nlinarith
    have hm := (mul_le_mul_of_nonneg_right hNK' (Real.exp_pos (-p)).le).trans
      (hN₁ N ((le_max_left N₁ (max N₂ N₃)).trans hN))
    exact mul_le_of_le_one_left (Real.exp_pos _).le hm
  obtain ⟨G,hG,hGt⟩ := htr f hf N ((le_max_right N₂ N₃).trans
    ((le_max_right N₁ (max N₂ N₃)).trans hN)) hN' times htimes hcard A hAm hprob
  have hgood := goodInitial_characterize (δ:=δ) hN1 hσ hσ'
  have hnull : productLaw f 0 N ((goodInitial (N:=N) δ σ)ᶜ) = 0 := by
    have hfm : Measurable (f 0) := (reference_slice_smooth hf (stop_padded hf ⟨le_rfl,hT.le⟩)).continuous.measurable
    have hprod : productLaw f 0 N =
        (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
      CoulombCutoff.initialLaw_eq_withDensity hfm
    rw [hprod]
    exact withDensity_absolutelyContinuous _ _ hgood.2.2.1
  refine ⟨G ∩ goodInitial δ σ,⟨hG.1.inter hgood.2.1,?_⟩,inter_subset_right,?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    rw [hnull,add_zero]
    exact hG.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  intro Z hZ
  have hstop := (stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ' hB hf N hN1).2.1 Z
  have hfacts := particleFlow_facts (δ:=δ) hN1 hσ hσ'
  have hpath := hfacts.2.1 Z hZ.2
  have hV (i : Fin N) (u : ℝ) :
      HasDerivAt (fun r => (particleFlow δ σ r Z i).2) (force δ σ (particleFlow δ σ u Z) i) u := by
    have h := hasDerivAt_pi.mp (hpath.2.2 u) i
    exact (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u h
  have hX (i : Fin N) (u : ℝ) :
      HasDerivAt (fun r => (particleFlow δ σ r Z i).1) (particleFlow δ σ u Z i).2 u := by
    have h := hasDerivAt_pi.mp (hpath.2.2 u) i
    exact (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u h
  have hgridcap (s : ℝ) (hs : s ∈ times) (hst : s ≤ stopTime δ σ T B f Z) (i : Fin N) :
      ‖particleFlow δ σ s Z i‖ ≤ L*p := by
    apply le_of_not_gt
    intro hh
    exact (hGt Z hZ.1).1 s hs hst ⟨mem_univ _,⟨i,hh⟩⟩
  have hvcap (t : ℝ) (ht : t ∈ Icc 0 (stopTime δ σ T B f Z)) (i : Fin N) :
      ‖(particleFlow δ σ t Z i).2‖ ≤ (L+1)*p := by
    obtain ⟨s,hs,hst,hd⟩ := hgrid t ⟨ht.1,ht.2.trans hstop.2⟩
    have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun r => (particleFlow δ σ r Z i).2) (C := (N:ℝ)^2)
      (fun u _ => (hV i u).differentiableAt)
      (fun u _ => by rw [(hV i u).deriv]; exact stop_force_cap hN1 hδ hσ hσ' _ _)
      (convex_Icc s t) (show s ∈ Icc s t from ⟨le_rfl,hst⟩)
      (show t ∈ Icc s t from ⟨hst,le_rfl⟩)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
    have hpow : (N:ℝ)^2*(1/(N:ℝ)^4) ≤ 1 := by
      rw [mul_one_div]
      apply (div_le_iff₀ (show 0 < (N:ℝ)^4 by positivity)).mpr
      rw [one_mul]
      exact pow_le_pow_right₀ hn1 (by norm_num)
    calc _ ≤ ‖(particleFlow δ σ t Z i).2-(particleFlow δ σ s Z i).2‖ +
            ‖(particleFlow δ σ s Z i).2‖ := norm_le_norm_sub_add _ _
      _ ≤ (N:ℝ)^2*(t-s) + L*p := add_le_add hnorm
        ((norm_snd_le _).trans (hgridcap s hs (hst.trans ht.2) i))
      _ ≤ 1 + L*p := add_le_add ((mul_le_mul_of_nonneg_left hd (by positivity)).trans hpow) le_rfl
      _ ≤ (L+1)*p := by nlinarith
  intro t ht i
  refine ⟨(hvcap t ht i).trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ hp.le
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1+T)).trans (le_max_right _ _)
  · have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun r => (particleFlow δ σ r Z i).1) (C := (L+1)*p)
      (fun u _ => (hX i u).differentiableAt)
      (fun u hu => by rw [(hX i u).deriv]; exact hvcap u ⟨hu.1,hu.2.trans ht.2⟩ i)
      (convex_Icc 0 t) (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.1⟩)
      (show t ∈ Icc 0 t from ⟨ht.1,le_rfl⟩)
    rw [sub_zero,Real.norm_of_nonneg ht.1] at hnorm
    calc _ ≤ ‖(particleFlow δ σ t Z i).1-(particleFlow δ σ 0 Z i).1‖ +
            ‖(particleFlow δ σ 0 Z i).1‖ := norm_le_norm_sub_add _ _
      _ ≤ (L+1)*p*t + L*p := add_le_add hnorm ((norm_fst_le _).trans
        (hgridcap 0 h0 hstop.1 i))
      _ ≤ ((L+1)*(1+T))*p := by
        have htT := ht.2.trans hstop.2
        nlinarith [mul_le_mul_of_nonneg_left htT (show 0 ≤ (L+1)*p by positivity)]
      _ ≤ C*(N:ℝ)^3 := mul_le_mul (le_max_right _ _) hpN hp.le
        (le_of_lt (lt_of_lt_of_le hC₀ (le_max_left _ _)))


end RepulsiveChaos
