module

public import CoulombCutoff.Long.S4Pair.ShortAverageTransfer
public import CoulombCutoff.Long.S4Pair.ShortAverageAssemblyAux
public import CoulombCutoff.Long.S4Pair.RAbs
public import CoulombCutoff.Long.S2Law.DeductionAux4
public import CoulombCutoff.Long.S3Shift.ExpLinear
public import CoulombCutoff.Long.S4Pair.CapAux
public import CoulombCutoff.Short.S2Log.ExceptionalTimes

/-! # Continuous-time transfer before the short-average stopping threshold -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- If a jointly measurable configuration event is exponentially rare at each
reference-product time, then the amount of time spent in it before the likelihood
stop is exponentially small, outside an exponentially small initial-law event.
No selection or measurability of the stopping time itself is required. -/
theorem shortAvg_stopped_times_transfer {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ)
    (hΦm : Measurable (fun q : ℝ × Config N => Φ q.1 q.2))
    (hlogm : Measurable (fun q : ℝ × Config N =>
      logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin q.1 q.2))
    {A B : ℝ} {E : Set (ℝ × Config N)} (hE : MeasurableSet E)
    (hrare : ∀ t ∈ Icc (0 : ℝ) T,
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z | (t,Z) ∈ E} ≤ ENNReal.ofReal (Real.exp (-(A*pLong β κ N)))) :
    let a := Real.exp ((B-A)*pLong β κ N/2)
    initialLaw fin N {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Icc (0 : ℝ) ts, logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤
        B*pLong β κ N) ∧ ENNReal.ofReal a <
      volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Φ t Z₀) ∈ E}} ≤ ENNReal.ofReal (T*a) := by
  intro a
  let p := pLong β κ N
  let g := referenceDensity ϕ Cg W fin φ N
  let H : Set (ℝ × Config N) :=
    {q | logRatio Φ g fin q.1 q.2 ≤ B*p} ∩ (fun q : ℝ × Config N => (q.1,Φ q.1 q.2)) ⁻¹' E
  have hH : MeasurableSet H :=
    (measurableSet_le hlogm measurable_const).inter
      (hE.preimage (measurable_fst.prodMk hΦm))
  let hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem,hP.T_pos,hP.β_mem,hP.c_pos,hP.κ_mem,hP.datum,hP.mollifier,hP.moll_const⟩
  let hLS : LongSolution ω T β c fin f φ := ⟨hS.sol,hS.init,hS.disp,hS.char⟩
  letI : IsProbabilityMeasure (initialLaw fin N) :=
    isProbabilityMeasure_initialLaw_of_isLongDatum hP.datum N
  have ha : 0 < a := Real.exp_pos _
  have hs : ∀ t ∈ Icc (0 : ℝ) T, initialLaw fin N {Z | (t,Z) ∈ H} ≤ ENNReal.ofReal (a^2) := by
    intro t ht
    have hh := transfer_g ω T β c κ W n fin ϕ Cg hLD C₀ f φ hLS N hS.two_le Kε
      hS.kernel Φ hΦ t ht B {Z | (t,Z) ∈ E}
    have hp : ENNReal.ofReal (Real.exp (B*p)) * ENNReal.ofReal (Real.exp (-(A*p))) =
        ENNReal.ofReal (a^2) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [a,p]
      ring
    rw [← hp]
    have incl : {Z : Config N | (t,Z) ∈ H} ⊆
        {Z : Config N | (t,Φ t Z) ∈ E ∧ logRatio Φ g fin t Z ≤ B*p} := by
      intro Z hZ
      exact ⟨hZ.2,hZ.1⟩
    exact (measure_mono incl).trans (hh.trans (mul_le_mul' le_rfl (hrare t ht)))
  have ht := exceptional_times_small (initialLaw fin N) hH hP.T_pos.le ha hs
  rw [sub_zero] at ht
  refine (measure_mono ?_).trans ht
  rintro Z ⟨ts, hts, hlog, hbad⟩
  exact hbad.trans_le (measure_mono fun t ht => ⟨⟨ht.1.1, ht.1.2.trans hts.2⟩, hlog t ht.1, ht.2⟩)

/-- The probability transfer specialized to the continuous particle flow and reference
density already provided by the long-paper datum. -/
theorem shortAvg_stopped_times_transfer_of_datum {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ)
    {A B : ℝ} {E : Set (ℝ × Config N)} (hE : MeasurableSet E)
    (hrare : ∀ t ∈ Icc (0 : ℝ) T,
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z | (t,Z) ∈ E} ≤ ENNReal.ofReal (Real.exp (-(A*pLong β κ N)))) :
    let a := Real.exp ((B-A)*pLong β κ N/2)
    initialLaw fin N {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Icc (0 : ℝ) ts, logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤
        B*pLong β κ N) ∧ ENNReal.ofReal a <
      volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Φ t Z₀) ∈ E}} ≤ ENNReal.ofReal (T*a) := by
  obtain ⟨_, _, _, _, _, henv⟩ := capEnv_facts hP
  obtain ⟨-, -, -, -, -, -, -, -, hg⟩ := henv f φ N Kε ob hS
  have hc := continuous_particleFlow_of_isCutoffKernel hS.kernel hΦ
  have hm := measurable_logRatio_prod hc hg.measurable hP.datum.measurable_fin
  exact shortAvg_stopped_times_transfer hP hS hΦ hc.measurable hm hE hrare

/-- Transfer failure of a shifted test back to the original law. The preimage
is covered by the original exceptional set and the inverse image of the shifted
exceptional set. No measurability of either good set is required for this bound. -/
theorem shortAvg_shifted_exception_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (tl inv : X → X) (O G I S : Set X) (ready : X → Prop) {a b : ℝ≥0∞}
    (hG : μ (O \ G) ≤ a) (hS : μ (inv '' (I ∩ S)) ≤ b)
    (hinv : ∀ Z ∈ G, Z ∈ O → inv (tl Z) = Z ∧ tl Z ∈ I ∧ ready Z) :
    μ {Z | Z ∈ O ∧ (¬ ready Z ∨ tl Z ∈ S)} ≤ a+b := by
  have hsub : {Z | Z ∈ O ∧ (¬ ready Z ∨ tl Z ∈ S)} ⊆ (O \ G) ∪ inv '' (I ∩ S) := by
    intro Z hZ
    by_cases hz : Z ∈ G
    · obtain ⟨heq, hI, hready⟩ := hinv Z hz hZ.1
      exact Or.inr ⟨tl Z, ⟨hI, hZ.2.resolve_left (not_not_intro hready)⟩, heq⟩
    · exact Or.inl ⟨hZ.1,hz⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hG hS))

/-- A polynomially bounded remainder on the exponentially short exceptional section
has negligible time integral, to any prescribed power of (N). -/
theorem shortAvg_exception_cost_negligible {β κ : ℝ} (hβ : 1/2 ≤ β) (hκ : 0 ≤ κ) (K D : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ E : Set ℝ, MeasurableSet E →
      volume E ≤ ENNReal.ofReal (Real.exp (-pLong β κ N)) →
      ∀ R : ℝ → ℝ≥0∞, (∀ t ∈ E, R t ≤ ENNReal.ofReal ((N : ℝ)^K)) →
      (∫⁻ t in E, R t) ≤ ENNReal.ofReal ((N : ℝ)^(-D)) := by
  obtain ⟨N₁, hN₁⟩ := shortAvg_block_union_negligible hβ hκ 0 (D+K) 1 zero_le_one
  refine ⟨max N₁ 1, fun N hN E hE hrare R hR => ?_⟩
  have hn : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N from lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hN))
  have hs : Real.exp (-pLong β κ N) ≤ (N : ℝ)^(-(D+K)) := by
    simpa using hN₁ N ((le_max_left _ _).trans hN) 1 (by simp)
  refine (shortAvg_bad_time_cost E R hE hrare hR).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _)]
  apply ENNReal.ofReal_le_ofReal
  calc (N : ℝ)^K * Real.exp (-pLong β κ N) ≤ (N : ℝ)^K * (N : ℝ)^(-(D+K)) :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

/-- The good original-to-shifted image changes velocities by at most `η` and
leaves positions unchanged. The product norm then costs no additional factor. -/
theorem shortAvg_shifted_mark_close {N : ℕ} (e : PairEnv) {Cb σ Cσ c₀ C₁ C₂ CΛ t : ℝ}
    {Z Zn : Config N} (hZ : e.orig N t Zn = Z)
    (hi : Zn ∈ ShiftImage e.sctx e.Kε (vlasovMeasure e.g t) e.β e.κ Cb σ Cσ c₀ C₁ C₂ CΛ t N) (i : Fin N) :
    (Zn i).1 = (Z i).1 ∧ ‖Zn i - Z i‖ ≤ etaScale e.β N := by
  have he : (e.orig N t Zn) i = Z i := congrFun hZ i
  have hx : (Zn i).1 = (Z i).1 := by
    simpa [PairEnv.orig, shiftInverse] using (congrArg (fun z : Phase => z.1) he)
  have hv := hi.2.1 i
  change ‖(Zn i).2 - ((e.orig N t Zn) i).2‖ ≤ etaScale e.β N at hv
  rw [he] at hv
  refine ⟨hx, ?_⟩
  rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, hx, sub_self, norm_zero]
  exact ⟨(norm_nonneg _).trans hv, hv⟩

/-- Launch each reference orbit at its actual position but its shifted velocity.
A pair visit over this window implies an actual visit, with an error proportional
to the elapsed time since the two launch positions agree. -/
theorem shortAvg_pair_visit_from_anchored {f : ℝ → Phase → ℝ} {ω : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : IsClassicalVPSolution ω f)
    (hφ : IsVlasovCharacteristic ω f φ) (hω : ω = 1 ∨ ω = -1)
    {X Y : ℝ → Phase} {a b C δ s ρ : ℝ} {z z' zref zref' : Phase}
    (hC : 0 ≤ C)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt (fun q => (X q).1) (X t).2 (Icc a b) t)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt (fun q => (Y q).1) (Y t).2 (Icc a b) t)
    (hLip : ∀ t ∈ Icc a b, ∀ u v, ‖φ t a u - φ t a v‖ ≤ C * ‖u-v‖)
    (hcloseX : ∀ t ∈ Icc a b, ‖X t - φ t 0 zref‖ ≤ δ)
    (hcloseY : ∀ t ∈ Icc a b, ‖Y t - φ t 0 zref'‖ ≤ δ)
    (hz : z.1 = (X a).1) (hz' : z'.1 = (Y a).1)
    (hd : ‖z-X a‖ ≤ δ) (hd' : ‖z'-Y a‖ ≤ δ) (hs : s ∈ Icc a b)
    (hvisit : ‖(φ s a z).1 - (φ s a z').1‖ ≤ ρ) :
    ‖(X s).1 - (Y s).1‖ ≤ ρ + 2*((1+2*C)*δ)*(s-a) := by
  have h₁ := shortAvg_anchored_characteristic hf hφ hω hC hX hLip hcloseX hz hd hs
  have h₂ := shortAvg_anchored_characteristic hf hφ hω hC hY hLip hcloseY hz' hd' hs
  have eq : (X s).1 - (Y s).1 =
      ((X s).1 - (φ s a z).1) + ((φ s a z).1 - (φ s a z').1) +
        ((φ s a z').1 - (Y s).1) := by abel
  rw [eq]
  have hrev : ‖(φ s a z').1 - (Y s).1‖ ≤ (1+2*C)*δ*(s-a) := by
    rwa [norm_sub_rev]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ hvisit))
    hrev)).trans_eq (by ring)

/-- Transfer an actual visit to the deterministic block-start reference graph.
The initial relative phase constraint follows from the same visit and the speed
bound on the preceding part of the block. The radius is enlarged only by the
elapsed-time positional error. -/
theorem shortAvg_block_ref_visit_of_actual {f : ℝ → Phase → ℝ} {ω : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : IsClassicalVPSolution ω f)
    (hφ : IsVlasovCharacteristic ω f φ) (hω : ω = 1 ∨ ω = -1)
    {X Y : ℝ → Phase} {a s J C δ ρ U D R : ℝ} {zref zref' : Phase}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hs : s ∈ Icc a (a+J))
    (hX : ∀ t ∈ Icc a s, HasDerivWithinAt (fun q => (X q).1) (X t).2 (Icc a s) t)
    (hY : ∀ t ∈ Icc a s, HasDerivWithinAt (fun q => (Y q).1) (Y t).2 (Icc a s) t)
    (hLip : ∀ t ∈ Icc a s, ∀ u v, ‖φ t a u - φ t a v‖ ≤ C * ‖u-v‖)
    (hcloseX : ∀ t ∈ Icc a s, ‖X t - φ t 0 zref‖ ≤ δ)
    (hcloseY : ∀ t ∈ Icc a s, ‖Y t - φ t 0 zref'‖ ≤ δ)
    (hV : ∀ t ∈ Icc a s, ‖(X t).2 - (Y t).2‖ ≤ U)
    (hvisit : ‖(X s).1 - (Y s).1‖ ≤ ρ)
    (hD : ρ+U*(s-a)+U ≤ D) (hR : ρ+2*((1+2*C)*δ)*(s-a) ≤ R) :
    (X a,Y a) ∈ shortAvgTubeRel (shortAvgRefPos φ a) J D R := by
  have hp := (shortAvg_phaseDist_at_block_start hs.1 hX hY hV hvisit).trans hD
  have hs' : s ∈ Icc a s := ⟨hs.1, le_rfl⟩
  have hnX : ‖X a-X a‖ ≤ δ := by simpa
  have hnY : ‖Y a-Y a‖ ≤ δ := by simpa
  have h₁ := shortAvg_anchored_characteristic hf hφ hω hC hX hLip hcloseX rfl hnX hs'
  have h₂ := shortAvg_anchored_characteristic hf hφ hω hC hY hLip hcloseY rfl hnY hs'
  have htime : s-a ∈ Icc 0 J := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  refine ⟨hp, s-a, htime, ?_⟩
  change ‖(φ (a+(s-a)) a (X a)).1 - (φ (a+(s-a)) a (Y a)).1‖ ≤ R
  rw [show a+(s-a) = s by ring]
  have eq : (φ s a (X a)).1 - (φ s a (Y a)).1 =
      ((φ s a (X a)).1 - (X s).1) + ((X s).1 - (Y s).1) +
        ((Y s).1 - (φ s a (Y a)).1) := by abel
  rw [eq]
  have hrev : ‖(φ s a (X a)).1 - (X s).1‖ ≤ (1+2*C)*δ*(s-a) := by
    rwa [norm_sub_rev]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hrev hvisit))
    h₂)).trans ((le_of_eq (by ring)).trans hR)

/-- Integrate a single medium-speed pair contribution. Any times which do not
contribute can have cost zero; the transfer to the larger tube is needed only
where there is a positive contribution. -/
theorem shortAvg_medium_pair_window {c : AvgCtx} {X V : ℝ → Pos} (u : Pos)
    {a b J Cv r N m M A t₀ : ℝ} (hJ : 0 ≤ J) (hCv : 0 < Cv) (hr : 0 < r)
    (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1) (hu : 0 < ‖u‖) (hM : 0 ≤ M)
    (hMU : m*M ≤ ‖u‖) (hMR : m^2*M ≤ r) (hA : 0 ≤ A)
    (hX : ∀ s, HasDerivAt X (V s) s) (hv : ∀ s ∈ Icc 0 J, ‖V s-u‖ ≤ ‖u‖/2)
    (z z' : ℝ → Phase) (cost : ℝ → ℝ≥0∞)
    (hdom : ∀ t ∈ Icc a b, cost t ≤ ENNReal.ofReal A *
      ENNReal.ofReal (‖u‖/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2 + ‖u‖/r^3)) *
        ENNReal.ofReal (visitTimeR c (3*r) m (t₀+t) (z t) (z' t)))
    (htravel : ∀ t ∈ Icc a b, cost t ≠ 0 → ∀ s ∈ Ioc 0 m,
      ‖c.relPos (t₀+t) s (z t) (z' t)‖ ≤ 3*r → t+s ∈ Icc 0 J ∧ ‖X (t+s)‖ ≤ Cv*r) :
    (∫⁻ t in Icc a b, cost t) ≤ ENNReal.ofReal (A * (32*Cv/(N*r))) := by
  apply shortAvg_integrated_shell_dom u hJ hCv hr hN hm hm1 hu hM hMU hMR hA hX hv cost
  intro t ht
  by_cases h : cost t = 0
  · rw [h]; exact zero_le
  have hc : Continuous X := continuous_iff_continuousAt.2 (fun t => (hX t).continuousAt)
  have he : MeasurableSet {s : ℝ | s ∈ Icc 0 J ∧ ‖X s‖ ≤ Cv*r} :=
    measurableSet_Icc.inter (isClosed_le hc.norm continuous_const).measurableSet
  exact (hdom t ht).trans (mul_le_mul' le_rfl
    (shortAvg_visitTime_le_window he (z t) (z' t) (htravel t ht h)))

/-- The counting estimate needed for shell costs is sharper than the polynomial
bound sufficient for the block-start probability union. -/
theorem shortAvgBlockIndices_card_sharp {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h) (hh1 : h ≤ 1) :
    ((shortAvgBlockIndices T h).card : ℝ) ≤ (T+1)/h := by
  have hh' : 1 ≤ 1/h := (le_div_iff₀ hh).2 (by simpa using hh1)
  rw [shortAvgBlockIndices, Finset.card_range, Nat.cast_add, Nat.cast_one, add_div]
  linarith [Nat.floor_le (div_nonneg hT hh.le)]

/-- The contribution of (O(p^2)) pairs per block, each costing (O(L^σ/(Nr))),
sums over shells and blocks with a uniform power saving for (σ<1/4). -/
theorem shortAvg_retained_budget {β κ T C σ : ℝ} (hβ : β ≤ 14/25)
    (hκ : κ < 1/100000) (hT : 0 ≤ T) (hC : 0 ≤ C) {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    let h := lScale N^(-(13 : ℝ))
    ((shortAvgBlockIndices T h).card : ℝ) *
        (C * lScale N^σ * pLong β κ N^2 / (N : ℝ)) *
        (∑ k ∈ Finset.range (K+1), (shellScaleLong β N k)⁻¹) ≤
      2*C*(T+1)*lScale N^(σ-1/4)*pLong β κ N := by
  intro h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hL1 : 1 ≤ lScale N := lScale_one_le hN
  have hL0 : 0 < lScale N := zero_lt_one.trans_le hL1
  have hh0 : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have heps : 0 < cutoffScale β N := capAux_cutoffScale_pos β hN
  have hcards := shortAvgBlockIndices_card_sharp hT hh0 hh1
  have hshell := rabs_shell_inv_sum_le β hN K
  have hshell0 : 0 ≤ ∑ k ∈ Finset.range (K+1), (shellScaleLong β N k)⁻¹ :=
    Finset.sum_nonneg fun k _ => (inv_pos.mpr (shellScaleLong_pos β hN k)).le
  have hpow := shortAvg_retained_block_scale hβ hκ hN
  have hp0 : 0 ≤ pLong β κ N := Real.rpow_nonneg hL0.le _
  have hT1 : 0 ≤ T+1 := by linarith
  calc _ ≤ (T+1)/h * (C * lScale N^σ * pLong β κ N^2 / (N : ℝ)) *
          (2*(cutoffScale β N)⁻¹) := by
        gcongr
    _ = 2*C*(T+1) * (lScale N^σ *
          (pLong β κ N / ((N : ℝ)*h*cutoffScale β N))) * pLong β κ N := by
        field_simp
        <;> ring
    _ ≤ 2*C*(T+1) * (lScale N^σ * lScale N^(-(1/4 : ℝ))) * pLong β κ N := by
        gcongr
    _ = _ := by rw [← Real.rpow_add hL0, sub_eq_add_neg]

/-- The window length fits inside the block with a full power of (L) to spare.
The block-start position and speed errors also fit strictly inside their
respective close-radius and moderate-speed thresholds. -/
theorem shortAvg_block_geometry_scales {β κ : ℝ} (hβ : β ≤ 14/25)
    (hκ : 0 ≤ κ) {N : ℕ} (hN : 1 ≤ N) :
    let h := lScale N^(-(13 : ℝ))
    mLong β κ N ≤ lScale N^(-(14 : ℝ)) ∧ mLong β κ N ≤ h ∧
    h * etaScale β N ≤ lScale N^(-(22 : ℝ)) ∧
    etaScale β N + h ≤ 2*lScale N^(-(9 : ℝ)) := by
  intro h
  obtain ⟨hL0,hL1,-,-,hlogη,-⟩ := largecost_logs β κ hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hη0 : 0 < etaScale β N := by unfold etaScale cutoffScale; positivity
  have hη : etaScale β N = lScale N ^ (-(21*(1-β))) :=
    (Real.log_injOn_pos hη0 (Real.rpow_pos_of_pos hL0 _))
      (hlogη.trans (Real.log_rpow hL0 _).symm)
  have he : 14 ≤ eExp β κ := by
    unfold eExp eZero aStar
    by_cases hY : yExp β ≤ 7/3
    · have h := le_max_left (21 - 3*((42+4*yExp β)/11)/2) ((21+3*yExp β)/2)
      linarith
    · have h := le_max_right (21 - 3*((42+4*yExp β)/11)/2) ((21+3*yExp β)/2)
      linarith
  have hm : mLong β κ N ≤ lScale N^(-(14 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  refine ⟨hm, hm.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)), ?_, ?_⟩
  · rw [hη]
    change lScale N^(-(13 : ℝ)) * lScale N^(-(21*(1-β))) ≤ _
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · rw [hη]
    have hη' : lScale N^(-(21*(1-β))) ≤ lScale N^(-(9 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hh : h ≤ lScale N^(-(9 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith

/-- A representative speed picked at one contributing time controls the whole
expanded block. A second shifted velocity measurement is allowed at another
contributing time, without imposing any bounds on actual accelerations. -/
theorem shortAvg_representative_speed {a b d A ε : ℝ} {V VR acc : ℝ → Pos}
    (hVR : ∀ s ∈ Icc a b, HasDerivWithinAt VR (acc s) (Icc a b) s)
    (hA : 0 ≤ A) (ha : ∀ s ∈ Icc a b, ‖acc s‖ ≤ A)
    (hv : ∀ s ∈ Icc a b, ‖V s - VR s‖ ≤ d)
    {t : ℝ} (ht : t ∈ Icc a b) (u : Pos)
    (hstart : ‖V t-u‖ ≤ ε) (hsmall : 2*d+A*(b-a)+2*ε ≤ ‖u‖/2) :
    (∀ s ∈ Icc a b, ‖V s-u‖ ≤ ‖u‖/2) ∧
    (∀ s ∈ Icc a b, ∀ w : Pos, ‖w-V s‖ ≤ ε → ‖w‖ ≤ 2*‖u‖) := by
  have he : 0 ≤ ε := (norm_nonneg _).trans hstart
  have h0 (s : ℝ) (hs : s ∈ Icc a b) : ‖V s-u‖ ≤ 2*d + A*(b-a) + ε := by
    rw [show V s-u = (V s-V t) + (V t-u) by abel]
    exact (norm_add_le _ _).trans
      (add_le_add (shortAvg_velocity_variation hVR hA ha hv hs ht) hstart)
  refine ⟨fun s hs => (h0 s hs).trans (by linarith), fun s hs w hw => ?_⟩
  have heq : w = (w-V s) + (V s-u) + u := by abel
  calc ‖w‖ ≤ ‖w-V s‖ + ‖V s-u‖ + ‖u‖ := by nth_rw 1 [heq]; exact norm_add₃_le
    _ ≤ _ := by linarith [h0 s hs, norm_nonneg u]

/-- Compose the two probability transfers for the short average: first move the
shifted exceptional test back to the original reference product law at each time,
then bound its occupation time before the likelihood threshold on particle paths.
The possibly nonmeasurable good-image witnesses occur only in the slice estimates. -/
theorem shortAvg_stopped_shifted_tests {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ)
    (tl : ℝ → Config N → Config N) (htl : Measurable (fun q : ℝ × Config N => (q.1,tl q.1 q.2)))
    {A B : ℝ} {O : Set (Config N)} {R S : Set (ℝ × Config N)}
    (hO : MeasurableSet O) (hR : MeasurableSet R) (hS' : MeasurableSet S)
    (hp : Real.log 2 ≤ pLong β κ N)
    (hrare : ∀ t ∈ Icc (0 : ℝ) T,
      let μ := Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
      let b := ENNReal.ofReal (Real.exp (-((A+1)*pLong β κ N)))
      ∃ (G I : Set (Config N)) (inv : Config N → Config N),
        μ (O \ G) ≤ b ∧ μ (inv '' (I ∩ {Z | (t,Z) ∈ S})) ≤ b ∧
        ∀ Z ∈ G, Z ∈ O → inv (tl t Z) = Z ∧ tl t Z ∈ I ∧ (t,Z) ∈ R) :
    let a := Real.exp ((B-A)*pLong β κ N/2)
    initialLaw fin N {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Icc (0 : ℝ) ts, logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤
        B*pLong β κ N) ∧ ENNReal.ofReal a <
      volume {t | t ∈ Icc (0 : ℝ) ts ∧ Φ t Z₀ ∈ O ∧
        ((t,Φ t Z₀) ∉ R ∨ (t,tl t (Φ t Z₀)) ∈ S)}} ≤ ENNReal.ofReal (T*a) := by
  let p := pLong β κ N
  let E : Set (ℝ × Config N) := Prod.snd ⁻¹' O ∩
    (Rᶜ ∪ (fun q : ℝ × Config N => (q.1,tl q.1 q.2)) ⁻¹' S)
  have hE : MeasurableSet E := (hO.preimage measurable_snd).inter
    (hR.compl.union (hS'.preimage htl))
  apply shortAvg_stopped_times_transfer_of_datum hP hS hΦ hE
  intro t ht
  obtain ⟨G, I, inv, hG, hBad, hgood⟩ := hrare t ht
  have h := shortAvg_shifted_exception_le _ (tl t) inv O G I {Z | (t,Z) ∈ S}
    (fun Z => (t,Z) ∈ R) hG hBad hgood
  refine h.trans ?_
  change ENNReal.ofReal (Real.exp (-((A+1)*p))) + ENNReal.ofReal (Real.exp (-((A+1)*p))) ≤ _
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

/-- A bound proved only above a threshold that depends on the stopping constants
can use a single earlier threshold (N≥1): enlarging the prefactor covers the
finite initial range by the trivial probability bound. -/
theorem shortAvg_enlarge_prefactor {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (hμ : ∀ N, μ N univ ≤ 1) (bad : ℕ → ℝ → Set Ω)
    (hanti : ∀ N, Antitone (bad N)) {D C : ℝ} (hD : 0 < D) {N₀ : ℕ}
    (hlarge : ∀ N ≥ N₀, μ N (bad N C) ≤ ENNReal.ofReal (C * (N : ℝ)^(-D))) :
    ∃ C' : ℝ, C ≤ C' ∧ ∀ N : ℕ, 1 ≤ N →
      μ N (bad N C') ≤ ENNReal.ofReal (C' * (N : ℝ)^(-D)) := by
  let C' := max C ((N₀ : ℝ)^D)
  have hc : C ≤ C' := le_max_left _ _
  refine ⟨C',hc,fun N hN => ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : 0 ≤ (N : ℝ)^(-D) := Real.rpow_nonneg hn.le _
  by_cases h : N₀ ≤ N
  · exact (measure_mono (hanti N hc)).trans ((hlarge N h).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hpow)))
  · have hh : (N : ℝ)^D ≤ (N₀ : ℝ)^D :=
      Real.rpow_le_rpow hn.le (by exact_mod_cast (not_le.mp h).le) hD.le
    have hh' : 1 ≤ C'*(N : ℝ)^(-D) := by
      calc 1 = (N : ℝ)^D*(N : ℝ)^(-D) := by rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hh.trans (le_max_right _ _)) hpow
    exact (measure_mono (subset_univ _)).trans ((hμ N).trans (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hh'))

end CoulombCutoff
