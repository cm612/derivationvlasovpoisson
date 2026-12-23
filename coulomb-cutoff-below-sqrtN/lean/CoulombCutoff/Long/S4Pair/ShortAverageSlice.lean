module

public import CoulombCutoff.Long.S4Pair.ShortAverageStoppedTimes
public import CoulombCutoff.Long.S4Pair.ShortAverageMeasurable
public import CoulombCutoff.Long.S4Pair.MeasAux
public import CoulombCutoff.Long.S4Pair.Each

/-! Slice transfer for a measurable actual-path test. The proof only uses
outer-measure majorants for the shifted sections. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- The bad set on the original marks can be measurable even if a shifted
test that certifies its rarity is not. Work with the measurable event in
space-time, and use outer measure for the two sets covering each slice. -/
theorem shortAvg_stopped_shifted_cover {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {A B : ℝ} {E : Set (ℝ × Config N)}
    (hE : MeasurableSet E) (hp : Real.log 2 ≤ pLong β κ N)
    (hcover : ∀ t ∈ Icc (0 : ℝ) T,
      let μ := Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
      let b := ENNReal.ofReal (Real.exp (-((A+1)*pLong β κ N)))
      ∃ O G I S : Set (Config N), ∃ tl inv : Config N → Config N,
        μ (O \ G) ≤ b ∧ μ (inv '' (I ∩ S)) ≤ b ∧
        ∀ Z, (t,Z) ∈ E → Z ∈ O ∧
          (Z ∈ G → inv (tl Z) = Z ∧ tl Z ∈ I ∧ tl Z ∈ S)) :
    let a := Real.exp ((B-A)*pLong β κ N/2)
    initialLaw fin N {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Icc (0 : ℝ) ts, logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤
        B*pLong β κ N) ∧ ENNReal.ofReal a <
      volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Φ t Z₀) ∈ E}} ≤ ENNReal.ofReal (T*a) := by
  apply shortAvg_stopped_times_transfer_of_datum hP hS hΦ hE
  intro t ht
  obtain ⟨O, G, I, S, tl, inv, hG, hS', htest⟩ := hcover t ht
  let p := pLong β κ N
  let b := ENNReal.ofReal (Real.exp (-((A+1)*p)))
  let μ := Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
  have hsub : {Z : Config N | (t,Z) ∈ E} ⊆ (O \ G) ∪ inv '' (I ∩ S) := by
    intro Z hZ
    obtain ⟨hO, hcert⟩ := htest Z hZ
    by_cases hg : Z ∈ G
    · obtain ⟨hinv, hI, hS''⟩ := hcert hg
      exact Or.inr ⟨tl Z, ⟨hI, hS''⟩, hinv⟩
    · exact Or.inl ⟨hO, hg⟩
  calc
    μ {Z | (t,Z) ∈ E} ≤ μ (O \ G) + μ (inv '' (I ∩ S)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ b+b := add_le_add hG hS'
    _ ≤ ENNReal.ofReal (Real.exp (-(A*p))) := by
      dsimp only [b]
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      have hp' : 2 ≤ Real.exp p := (Real.log_le_iff_le_exp (by norm_num)).1 hp
      have hrewrite : Real.exp (-((A+1)*p)) * Real.exp p = Real.exp (-(A*p)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc _ = Real.exp (-((A+1)*p)) * 2 := by ring
        _ ≤ Real.exp (-((A+1)*p)) * Real.exp p :=
          mul_le_mul_of_nonneg_left hp' (Real.exp_pos _).le
        _ = _ := hrewrite

/-- Count irregular cutoff times and large acceleration or omission counts,
only on occupied regular marks.  Atypical regularity itself is handled by
the almost-everywhere trajectory lemma, not by fixed-time concentration. -/
def shortAvgBadTests {N : ℕ} (e : PairEnv) (Cb cc T M C₁ C₂ A B U : ℝ)
    (tl Ψ : ℝ → Config N → Config N) (G : ℝ → Config N → Finset (Fin N)) :
    Set (ℝ × Config N) :=
  {q | OccupationCondition e.β C₁ C₂ q.2 ∧ q ∈ e.regSet Cb cc N T M tl Ψ ∧
    (¬ e.CutoffNear Cb cc N Ψ q.1 q.2 ∨
      (∃ i : Fin N, A < ‖e.eVelPath (shiftPath Ψ tl q.1 q.2) q.1 i‖) ∨
      B < (↑((G q.1 (tl q.1 q.2))ᶜ.card) : ℝ) ∨
      (∃ i : Fin N, U < e.Bi Cb N q.1 (tl q.1 q.2) i) ∨
      ∃ i : Fin N, etaScale e.β N < ‖tl q.1 q.2 i - q.2 i‖)}

set_option maxHeartbeats 1200000 in
/-- The tests are applied to the original time/marks, so their occupation
time is measurable even when the shifted rarity witness is only a set. -/
theorem shortAvg_badTests_measurable {N : ℕ} (e : PairEnv)
    {Cb cc T M C₁ C₂ A B U : ℝ} (hT : 0 ≤ T)
    {tl Ψ : ℝ → Config N → Config N}
    {G : ℝ → Config N → Finset (Fin N)}
    (hO : MeasurableSet {Z : Config N | OccupationCondition e.β C₁ C₂ Z})
    (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2) (Icc 0 T ×ˢ univ))
    (hΨ0 : Ψ 0 = id) (hΨc : Continuous (Function.uncurry Ψ))
    (hF : Continuous (particleField e.Kε : Config N → Config N))
    (hφc : Continuous fun p : ℝ × ℝ × Phase => e.φ p.1 p.2.1 p.2.2)
    (hfield : Continuous fun q : ℝ × Pos => selfField e.ω e.f q.1 q.2)
    (hcut : ∀ s, Continuous fun Z : Config N =>
      shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) s Z)
    (hG : ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ G q.1 q.2}) :
    MeasurableSet (shortAvgBadTests e Cb cc T M C₁ C₂ A B U tl Ψ G) := by
  have hreg := e.measAux_measurableSet_regSet (M₀ := M) hT htl hΨc hF hcut
  have hnear : MeasurableSet {q : ℝ × Config N | e.CutoffNear Cb cc N Ψ q.1 q.2} := by
    refine measAux_measurableSet_eventually (fun q s =>
      shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) s (Ψ (s - q.1) q.2)) ?_
    intro s
    exact (hcut s).comp (hΨc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))
  have htest := shortAvg_accel_or_omitted_bad_measurableSet e hT htl hΨ0 hΨc hfield G hG A B
  let tlc : ℝ → Config N → Config N := fun t Z => tl (clampT T t) Z
  have htlc : Continuous (fun q : ℝ × Config N => tlc q.1 q.2) :=
    measAux_continuous_clamp hT htl
  have hBi : MeasurableSet (⋃ i : Fin N, {q : ℝ × Config N | U < e.Bi Cb N q.1 (tlc q.1 q.2) i}) := by
    refine MeasurableSet.iUnion fun i => ?_
    have hm₁ : Measurable (fun q : ℝ × Config N => (q.1,tlc q.1 q.2)) :=
      measurable_fst.prodMk htlc.measurable
    have hm₂ : Measurable (fun q : ℝ × Config N => e.Bi Cb N q.1 q.2 i) :=
      e.sctx.measAux_measurable_bRow hφc Cb (cutoffScale e.β N) (mLong e.β e.κ N) i
    have hc : Measurable (fun _ : ℝ × Config N => U) := measurable_const
    have hBset : MeasurableSet {q : ℝ × Config N | U < e.Bi Cb N q.1 q.2 i} :=
      measurableSet_lt hc hm₂
    have hs := hBset.preimage hm₁
    exact hs
  have hshift : MeasurableSet (⋃ i : Fin N, {q : ℝ × Config N |
      etaScale e.β N < ‖tlc q.1 q.2 i - q.2 i‖}) := by
    refine MeasurableSet.iUnion fun i => ?_
    have ha : Continuous fun q : ℝ × Config N => tlc q.1 q.2 i :=
      (continuous_apply i).comp htlc
    have hb : Continuous fun q : ℝ × Config N => q.2 i :=
      (continuous_apply i).comp continuous_snd
    have hd : Measurable (fun q : ℝ × Config N => ‖tlc q.1 q.2 i - q.2 i‖) :=
      (ha.sub hb).norm.measurable
    have hc : Measurable (fun _ : ℝ × Config N => etaScale e.β N) := measurable_const
    exact measurableSet_lt hc hd
  have hmeas := (hO.preimage measurable_snd).inter
    (hreg.inter (hnear.compl.union (htest.union (hBi.union hshift))))
  convert hmeas using 1
  ext q
  simp only [shortAvgBadTests, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_union, mem_compl_iff, mem_iUnion]
  refine and_congr_right fun _ => and_congr_right fun hq => ?_
  have ht : q.1 ∈ Ioo 0 T := hq.1
  have he : tlc q.1 q.2 = tl q.1 q.2 := congrArg (fun u => tl u q.2)
    (clampT_of_mem (Ioo_subset_Icc_self ht))
  simp only [ht, true_and, he, or_assoc]
  rfl

/-- The cutoff-near and regularity prerequisites give the residual equation;
the two remaining bad tests then imply failure of the uniform shifted tests
for every residual solution and for the chosen omitted-label bound. -/
theorem shortAvg_badTests_shifted {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩)
    {Cb cc c₁ M C₁ C₂ A B U t : ℝ} {Z : Config N}
    {tl Ψ : ℝ → Config N → Config N} (hΨ : IsParticleFlow Kε Ψ)
    (htl : e.IsShiftMap Cb cc c₁ T N tl)
    (G : ℝ → Config N → Finset (Fin N))
    (hnear : e.CutoffNear Cb cc N Ψ t Z)
    (hclose : ∀ i, ‖tl t Z i - Z i‖ ≤ etaScale e.β N)
    (hbad : (t,Z) ∈ shortAvgBadTests e Cb cc T M C₁ C₂ A B U tl Ψ G) :
    ¬ ((∀ ev : Fin N → Pos, e.ResidualEq N t (tl t Z) ev → ∀ i, ‖ev i‖ ≤ A) ∧
      (↑((G t (tl t Z))ᶜ.card) : ℝ) ≤ B ∧
      ∀ i, e.Bi Cb N t (tl t Z) i ≤ U) := by
  intro hg
  have hreg : (t,Z) ∈ e.regSet Cb cc N T M tl Ψ := hbad.2.1
  have hres := (PairEnv.rcal_sub_flowDerivCap_eq hP hS e he htl hΨ hreg hnear).1
  rcases hbad.2.2.resolve_left (not_not_intro hnear) with ⟨i, hi⟩ | hc | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact (not_lt_of_ge (hg.1 _ hres i)) hi
  · exact (not_lt_of_ge hg.2.1) hc
  · exact (not_lt_of_ge (hg.2.2 i)) hi
  · exact (not_lt_of_ge (hclose i)) hi

/-- The complements of the measurable bad tests give exactly the bounds used
on contributing times. Original occupation and regularity are separate
hypotheses; nothing is assumed about nonregular times. -/
theorem shortAvg_goodTests {N : ℕ} (e : PairEnv)
    {Cb cc T M C₁ C₂ A B U t : ℝ} {Z : Config N}
    {tl Φ : ℝ → Config N → Config N} {G : ℝ → Config N → Finset (Fin N)}
    (hOcc : OccupationCondition e.β C₁ C₂ Z)
    (hReg : (t,Z) ∈ e.regSet Cb cc N T M tl Φ)
    (hgood : (t,Z) ∉ shortAvgBadTests e Cb cc T M C₁ C₂ A B U tl Φ G) :
    e.CutoffNear Cb cc N Φ t Z ∧
      (∀ i, ‖e.eVelPath (shiftPath Φ tl t Z) t i‖ ≤ A) ∧
      (↑((G t (tl t Z))ᶜ.card) : ℝ) ≤ B ∧
      (∀ i, e.Bi Cb N t (tl t Z) i ≤ U) ∧
      (∀ i, ‖tl t Z i - Z i‖ ≤ etaScale e.β N) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra hn
    exact hgood ⟨hOcc,hReg,Or.inl hn⟩
  · intro i
    by_contra! hn
    exact hgood ⟨hOcc,hReg,Or.inr (Or.inl ⟨i,hn⟩)⟩
  · by_contra! hn
    exact hgood ⟨hOcc,hReg,Or.inr (Or.inr (Or.inl hn))⟩
  · intro i
    by_contra! hn
    exact hgood ⟨hOcc,hReg,Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hn⟩)))⟩
  · intro i
    by_contra! hn
    exact hgood ⟨hOcc,hReg,Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hn⟩)))⟩


/-- The two shifted tests needed for the cutoff/acceleration/omission bad
event share one rarity budget.  The row-good witness may use a smaller
loss exponent than the maximal selector fixed in the final statement. -/
theorem shortAvg_shifted_accel_omission :
    PairFixedTimeShift fun N σ _ _ _ _ CA e t Z =>
      (∀ ev : Fin N → Pos, e.ResidualEq N t Z ev →
        ∀ i, ‖ev i‖ ≤ CA * lScale N ^ σ * M1Long e.β N) ∧
      (∃ G : Finset (Fin N), IsRowGoodLong e N t Z σ G ∧
        (Gᶜ.card : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N) := by
  let P (N : ℕ) (σ _ CA : ℝ) (e : PairEnv) (t : ℝ) (Z : Config N) :=
    ∀ ev : Fin N → Pos, e.ResidualEq N t Z ev →
      ∀ i, ‖ev i‖ ≤ CA * lScale N ^ σ * M1Long e.β N
  let Q (N : ℕ) (σ _ CA : ℝ) (e : PairEnv) (t : ℝ) (Z : Config N) :=
    ∃ G : Finset (Fin N), IsRowGoodLong e N t Z σ G ∧
      (Gᶜ.card : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N
  have hEach : PairFixedTimeShift fun N σ _ Cb _ _ CA e t Z => P N σ Cb CA e t Z := by
    intro ω T β c C₀ κ χ W n fin ϕ Cg hP
    obtain ⟨c₁,hc₁,H⟩ := ei_row_bounds ω T β c C₀ κ χ W n fin ϕ Cg hP
    refine ⟨c₁,hc₁,fun Cb hCb σ hσ => ?_⟩
    obtain ⟨C,H⟩ := H Cb hCb σ hσ
    refine ⟨C,fun A hA C₁ C₂ hC₁ => ?_⟩
    obtain ⟨CA,N₀,H⟩ := H A hA C₁ C₂ hC₁
    refine ⟨CA,N₀,fun f φ N Kε ob hS hN t ht => ?_⟩
    have hRare := H f φ N Kε ob hS hN t ht
    unfold ParamExcLong at hRare ⊢
    refine (measure_mono ?_).trans hRare
    intro Z hZ
    refine ⟨hZ.1, fun hgood => hZ.2 ?_⟩
    exact fun ev he => (hgood ev he).1
  apply pairFixedTimeShift_and (P := P) (Q := Q) _ _ hEach rowGood_exists_long
  · intro N σ Cb CA CA' e t Z hC h ev he i
    refine (h ev he i).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (by unfold lScale; positivity) _))
      (Real.rpow_nonneg (by unfold lScale; positivity) _)
  · intro N σ Cb CA CA' e t Z hC h
    obtain ⟨G,hG,hcard⟩ := h
    refine ⟨G,hG,hcard.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (by unfold lScale; positivity) _))
      (Real.rpow_nonneg (by unfold lScale; positivity) _)

/-- The shifted row-B estimate in the common fixed-time shell. -/
theorem shortAvg_shifted_rowsB :
    PairFixedTimeShift fun N σ _ Cb _ _ CA e t Z =>
      ∀ i, e.Bi Cb N t Z i ≤ CA * lScale N ^ σ * (mLong e.β e.κ N * M1Long e.β N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem,hP.T_pos,hP.β_mem,hP.c_pos,hP.κ_mem,hP.datum,hP.mollifier,hP.moll_const⟩
  refine ⟨1,one_pos,fun Cb hCb σ hσ => ⟨0,fun A hA C₁ C₂ hC₁ => ?_⟩⟩
  obtain ⟨_, _, H⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hP.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨CA,N₀,H⟩ := H σ hσ A hA
  refine ⟨CA,N₀,fun f φ N Kε ob hS hN t ht => ?_⟩
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol,hS.init,hS.disp,hS.char⟩
  have hRare := H f φ hLS N hN t ht
  unfold ParamExcLong ParamExceptionalAt at *
  refine (measure_mono ?_).trans hRare
  intro Z hZ
  exact ⟨hZ.1,fun h => hZ.2 h.1⟩

/-- Share the rarity budget between the acceleration, omitted count and B rows. -/
theorem shortAvg_shifted_basic :
    PairFixedTimeShift fun N σ _ Cb _ _ CA e t Z =>
      ((∀ ev : Fin N → Pos, e.ResidualEq N t Z ev →
        ∀ i, ‖ev i‖ ≤ CA * lScale N ^ σ * M1Long e.β N) ∧
      (∃ G : Finset (Fin N), IsRowGoodLong e N t Z σ G ∧
        (Gᶜ.card : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N)) ∧
      (∀ i, e.Bi Cb N t Z i ≤ CA * lScale N ^ σ * (mLong e.β e.κ N * M1Long e.β N)) := by
  apply pairFixedTimeShift_and _ _ shortAvg_shifted_accel_omission shortAvg_shifted_rowsB
  · intro N σ Cb CA CA' e t Z hC h
    have hCL : CA*lScale N^σ ≤ CA'*lScale N^σ :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by unfold lScale; positivity) _)
    constructor
    · intro ev he i
      exact (h.1 ev he i).trans (mul_le_mul_of_nonneg_right hCL
        (Real.rpow_nonneg (by unfold lScale; positivity) _))
    · obtain ⟨G,hG,hcard⟩ := h.2
      exact ⟨G,hG,hcard.trans (mul_le_mul_of_nonneg_right hCL
        (Real.rpow_nonneg (by unfold lScale; positivity) _))⟩
  · intro N σ Cb CA CA' e t Z hC h i
    refine (h i).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by unfold lScale; positivity) _)
    · unfold mLong M1Long lScale
      positivity


/-- The transfer majorant rescales in its score constant, so a ready-made
majorant at one positive row constant works at any other positive row
constant. This avoids restricting the quantified parameter of Proposition 5. -/
theorem shortAvg_bHat_rescale (c : AvgCtx) {Cb : ℝ} (hCb : Cb ≠ 0)
    (Cref Λ ε : ℝ) (N : ℕ) (m t : ℝ) (z y : Phase) :
    bHat c Cb (ε) (Λ * (Cref/Cb)) N m t z y = bHat c Cref ε Λ N m t z y := by
  unfold bHat AvgCtx.bPair AvgCtx.jPair
  field_simp
  <;> ring


end CoulombCutoff

