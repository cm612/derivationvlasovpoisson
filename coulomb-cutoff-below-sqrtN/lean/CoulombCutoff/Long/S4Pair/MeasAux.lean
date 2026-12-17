module

public import CoulombCutoff.Long.S4Pair.FixedCoreDet

/-!
# Proposition 5 of rev3: measurability of `R` (node B.2.1, `logR_measurable`)

Auxiliary results for `logR_measurable` (`AssemblyAuxFixed`; rev3 L1509-1511: "the change is
measurable"; node B.2.1): the function `R = logR` (`AssemblyAux`) is jointly measurable in `(t, Z)`.

Route (the informal proof of `logR_measurable`):
* `measAux_measurableSet_eventually`: a condition "`H(q, s) = 1` for `s` near `q.1`" with `H(·, s)`
  continuous is an `F_σ` (countable union over `δ = 1/(n+1)` of closed sets);
* `PairEnv.measAux_measurableSet_extraDiff`: the set where `ExtraDiff` holds is Borel (finite
  intersections of differentiability sets, `measurableSet_of_differentiableAt`);
* `PairEnv.measAux_measurableSet_regSet`: `regSet` is Borel, with `tl` replaced by its time-clamped
  version `tl(clamp t, ·)` (equal near every `t ∈ (0, T)`), which is jointly continuous when `tl` is
  continuous on `[0, T] × Config N` (B.4.15 (0)); the path differentiability set is
  `measurableSet_of_differentiableAt_with_param`;
* `PairEnv.measAux_measurable_logR_of`: `R` is measurable, given the joint continuity of
  `P^m, B^m` with clamped time, the measurability of `B_i`, and the continuity of the cutoff of
  `eq:inverse` in `Z` (`measurable_fderiv_with_param` for `g^m, h^m`, `measurable_deriv_with_param`
  for `e_i = eVelPath`);
* the three analytic inputs for the data of §4: `PairEnv.measAux_continuous_primPB_clamp`
  (transport to the base time `0` as `continuousOn_Ukernel_char`), `PairEnv.measAux_measurable_Bi`
  (a parametric integral of a jointly measurable integrand), and
  `PairEnv.measAux_continuous_shiftCutoff` (a parametric integral of a continuous integrand).

Differs from the paper: none (the paper asserts measurability without proof).

Main declarations: `PairEnv.measAux_measurable_logR_of`, `PairEnv.measAux_continuous_primPB_clamp`,
`PairEnv.measAux_measurable_Bi`, `PairEnv.measAux_continuous_shiftCutoff`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### Generic measurability facts -/

/-- A condition "`H(q, s) = 1` for all `s` near `q.1`" is Borel in `q = (t, Z)` when every
`H(·, s)` is continuous: it is the union over `n` of the closed sets
`{q | ∀ s, |s - q.1| < 1/(n+1) → H(q, s) = 1}`. -/
theorem measAux_measurableSet_eventually {N : ℕ} (H : ℝ × Config N → ℝ → ℝ)
    (hH : ∀ s, Continuous fun q => H q s) :
    MeasurableSet {q : ℝ × Config N | ∀ᶠ s in 𝓝 q.1, H q s = 1} := by
  have hG : ∀ n : ℕ, IsClosed
      {q : ℝ × Config N | ∀ s, |s - q.1| < 1 / ((n : ℝ) + 1) → H q s = 1} := by
    intro n
    have e : {q : ℝ × Config N | ∀ s, |s - q.1| < 1 / ((n : ℝ) + 1) → H q s = 1} =
        ⋂ s : ℝ, ({q : ℝ × Config N | 1 / ((n : ℝ) + 1) ≤ |s - q.1|} ∪
          {q : ℝ × Config N | H q s = 1}) := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, mem_union]
      refine forall_congr' fun s => ?_
      rw [imp_iff_not_or, not_lt]
    rw [e]
    exact isClosed_iInter fun s => (isClosed_le continuous_const
      (continuous_const.sub continuous_fst).abs).union (isClosed_eq (hH s) continuous_const)
  have e : {q : ℝ × Config N | ∀ᶠ s in 𝓝 q.1, H q s = 1} =
      ⋃ n : ℕ, {q : ℝ × Config N | ∀ s, |s - q.1| < 1 / ((n : ℝ) + 1) → H q s = 1} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, Metric.eventually_nhds_iff, Real.dist_eq]
    constructor
    · rintro ⟨ε, hε, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, fun s hs => h (hs.trans hn)⟩
    · rintro ⟨n, h⟩
      exact ⟨1 / ((n : ℝ) + 1), by positivity, fun s hs => h s hs⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (hG n).measurableSet

/-- The time-clamped map `(t, Z) ↦ tl(clamp t, Z)` is continuous when `tl` is continuous on
`[0, T] × Config N`. -/
theorem measAux_continuous_clamp {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {tl : ℝ → Config N → Config N}
    (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2)
      (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))) :
    Continuous (fun q : ℝ × Config N => tl (clampT T q.1) q.2) :=
  htl.comp_continuous (((continuous_clampT T).comp continuous_fst).prodMk continuous_snd)
    (fun q => ⟨clampT_mem hT q.1, mem_univ _⟩)

/-- The family of paths `s ↦ tl(s, Ψ_{s-t} Z)`, parametrised by `(t, Z)`, is jointly continuous for
a jointly continuous `tl` (in practice the time-clamped map). -/
theorem measAux_continuous_pathFamily {N : ℕ} {tl Ψ : ℝ → Config N → Config N}
    (htlc : Continuous (fun q : ℝ × Config N => tl q.1 q.2))
    (hΨc : Continuous (Function.uncurry Ψ)) :
    Continuous (Function.uncurry fun (p : ℝ × Config N) (s : ℝ) =>
      tl s (Ψ (s - p.1) p.2)) := by
  have h1 : Continuous fun q : (ℝ × Config N) × ℝ => Ψ (q.2 - q.1.1) q.1.2 :=
    hΨc.comp ((continuous_snd.sub (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst))
  exact htlc.comp (continuous_snd.prodMk h1)

/-! ### The differentiability sets -/

/-- The set where `ExtraDiff` holds is Borel. -/
theorem PairEnv.measAux_measurableSet_extraDiff (e : PairEnv) (N : ℕ) :
    MeasurableSet {p : ℝ × Config N | e.ExtraDiff N p.1 p.2} := by
  have h1 : ∀ l : ℝ, ∀ i j : Fin N, Measurable fun p : ℝ × Config N =>
      DifferentiableAt ℝ (fun q : ℝ × Config N => e.primP N l q.1 (q.2 i) (q.2 j)) p :=
    fun l i j => measurableSet_setOfPred.1 (measurableSet_of_differentiableAt ℝ _)
  have h2 : ∀ i : Fin N, Measurable fun p : ℝ × Config N =>
      DifferentiableAt ℝ (fun q : ℝ × Config N => e.weight N q.1 q.2 i) p :=
    fun i => measurableSet_setOfPred.1 (measurableSet_of_differentiableAt ℝ _)
  have h3 : ∀ i k : Fin N, Measurable fun p : ℝ × Config N =>
      DifferentiableAt ℝ (fun p' : ℝ × Phase × Phase => e.dik N p'.1 p'.2.1 p'.2.2)
        (p.1, p.2 i, p.2 k) := by
    intro i k
    have hc : Continuous fun p : ℝ × Config N => ((p.1, p.2 i, p.2 k) : ℝ × Phase × Phase) := by
      fun_prop
    exact measurableSet_setOfPred.1 ((measurableSet_of_differentiableAt ℝ _).preimage hc.measurable)
  have e1 : (fun p : ℝ × Config N => e.ExtraDiff N p.1 p.2) = fun p =>
      ((∀ i j : Fin N, i ≠ j → DifferentiableAt ℝ
          (fun q : ℝ × Config N => e.primP N (mLong e.β e.κ N) q.1 (q.2 i) (q.2 j)) p) ∧
        (∀ i j : Fin N, i ≠ j → DifferentiableAt ℝ
          (fun q : ℝ × Config N => e.primP N (tauLong e.β e.κ N) q.1 (q.2 i) (q.2 j)) p)) ∧
      (∀ i : Fin N, DifferentiableAt ℝ (fun q : ℝ × Config N => e.weight N q.1 q.2 i) p) ∧
      (∀ i k : Fin N, i ≠ k → DifferentiableAt ℝ
        (fun p' : ℝ × Phase × Phase => e.dik N p'.1 p'.2.1 p'.2.2) (p.1, p.2 i, p.2 k)) := by
    funext p
    simp only [PairEnv.ExtraDiff, forall_eq_or_imp, forall_eq]
  refine measurableSet_setOfPred.2 ?_
  rw [e1]
  refine (Measurable.and ?_ ?_).and ((Measurable.forall h2).and ?_)
  · exact Measurable.forall fun i => Measurable.forall fun j =>
      measurable_const.imp (h1 _ i j)
  · exact Measurable.forall fun i => Measurable.forall fun j =>
      measurable_const.imp (h1 _ i j)
  · exact Measurable.forall fun i => Measurable.forall fun k =>
      measurable_const.imp (h3 i k)

/-- **`regSet` is Borel** when `tl` is continuous on `[0, T] × Config N` (B.4.15 (0)), the flow `Ψ`
is jointly continuous, the particle field is continuous and the cutoff of `eq:inverse` is
continuous in `Z`.  Near every `t ∈ (0, T)`, `tl` agrees with its time-clamped version, so the
path differentiability set is `measurableSet_of_differentiableAt_with_param` for the jointly
continuous clamped family; `CutoffNear` is `measAux_measurableSet_eventually`. -/
theorem PairEnv.measAux_measurableSet_regSet (e : PairEnv) {Cb cc : ℝ} {N : ℕ} {T M₀ : ℝ}
    (hT : 0 ≤ T) {tl Ψ : ℝ → Config N → Config N}
    (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2)
      (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N))))
    (hΨc : Continuous (Function.uncurry Ψ))
    (hF : Continuous (particleField e.Kε : Config N → Config N))
    (hcut : ∀ s, Continuous fun Z : Config N =>
      shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) s Z) :
    MeasurableSet (e.regSet Cb cc N T M₀ tl Ψ) := by
  set tlc : ℝ → Config N → Config N := fun s Z => tl (clampT T s) Z with htlc_def
  have htlc : Continuous (fun q : ℝ × Config N => tlc q.1 q.2) := measAux_continuous_clamp hT htl
  have hpath : ∀ q : ℝ × Config N, q.1 ∈ Ioo (0 : ℝ) T →
      shiftPath Ψ tl q.1 q.2 =ᶠ[𝓝 q.1] shiftPath Ψ tlc q.1 q.2 := by
    intro q hq
    filter_upwards [Icc_mem_nhds hq.1 hq.2] with s hs
    simp only [shiftPath, htlc_def, clampT_of_mem hs]
  have htlq : ∀ q : ℝ × Config N, q.1 ∈ Ioo (0 : ℝ) T → tl q.1 q.2 = tlc q.1 q.2 :=
    fun q hq => by simp only [htlc_def, clampT_of_mem (Ioo_subset_Icc_self hq)]
  set F : ℝ × Config N → ℝ := fun q => e.Pfull N tl q.1 q.2 with hF_def
  have e1 : e.regSet Cb cc N T M₀ tl Ψ =
      {q : ℝ × Config N | q.1 ∈ Ioo (0 : ℝ) T} ∩ {q | DifferentiableAt ℝ F q} ∩
        {q | |fderiv ℝ F q (1, particleField e.Kε q.2)| ≤ M₀} ∩
        {q | DifferentiableAt ℝ (shiftPath Ψ tlc q.1 q.2) q.1} ∩
        ({q | ¬ e.CutoffNear Cb cc N Ψ q.1 q.2} ∪ {q | e.ExtraDiff N q.1 (tlc q.1 q.2)}) := by
    ext q
    simp only [PairEnv.regSet, mem_ofPred_eq, mem_inter_iff, mem_union]
    constructor
    · rintro ⟨hq, h1, h2, h3, h4⟩
      refine ⟨⟨⟨⟨hq, h1⟩, h2⟩, (hpath q hq).differentiableAt_iff.1 h3⟩, ?_⟩
      by_cases hc : e.CutoffNear Cb cc N Ψ q.1 q.2
      · right
        rw [← htlq q hq]
        exact h4 hc
      · left
        exact hc
    · rintro ⟨⟨⟨⟨hq, h1⟩, h2⟩, h3⟩, h4⟩
      refine ⟨hq, h1, h2, (hpath q hq).differentiableAt_iff.2 h3, fun hc => ?_⟩
      rcases h4 with h4 | h4
      · exact absurd hc h4
      · rw [htlq q hq]
        exact h4
  rw [e1]
  have m1 : MeasurableSet {q : ℝ × Config N | q.1 ∈ Ioo (0 : ℝ) T} :=
    measurableSet_Ioo.preimage measurable_fst
  have m2 : MeasurableSet {q : ℝ × Config N | DifferentiableAt ℝ F q} :=
    measurableSet_of_differentiableAt ℝ F
  have m3 : MeasurableSet
      {q : ℝ × Config N | |fderiv ℝ F q (1, particleField e.Kε q.2)| ≤ M₀} := by
    have hv : Measurable fun q : ℝ × Config N => ((1 : ℝ), particleField e.Kε q.2) :=
      measurable_const.prodMk (hF.measurable.comp measurable_snd)
    have hd : Measurable fun q : ℝ × Config N => fderiv ℝ F q (1, particleField e.Kε q.2) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × Config N) (F := ℝ)).continuous.measurable.comp
        ((measurable_fderiv ℝ F).prodMk hv)
    exact measurableSet_le hd.abs measurable_const
  have m4 : MeasurableSet
      {q : ℝ × Config N | DifferentiableAt ℝ (shiftPath Ψ tlc q.1 q.2) q.1} := by
    have h := measurableSet_of_differentiableAt_with_param ℝ
      (measAux_continuous_pathFamily htlc hΨc)
    exact h.preimage (measurable_id.prodMk measurable_fst)
  have m5 : MeasurableSet {q : ℝ × Config N | e.CutoffNear Cb cc N Ψ q.1 q.2} := by
    refine measAux_measurableSet_eventually (fun q s =>
      shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) s (Ψ (s - q.1) q.2)) ?_
    intro s
    exact (hcut s).comp (hΨc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))
  have m6 : MeasurableSet {q : ℝ × Config N | e.ExtraDiff N q.1 (tlc q.1 q.2)} :=
    (e.measAux_measurableSet_extraDiff N).preimage (measurable_fst.prodMk htlc.measurable)
  exact (((m1.inter m2).inter m3).inter m4).inter (m5.compl.union m6)

/-- `g^l = ∇_v P^l` and `h^l = ∇_x P^l` are jointly measurable in `(t, z, z')` (clamped time) when
`P^l` is jointly continuous with clamped time (`measurable_fderiv_with_param`). -/
theorem PairEnv.measAux_measurable_gP_hP (e : PairEnv) {N : ℕ} {l T : ℝ}
    (hP : Continuous fun p : ℝ × Phase × Phase => e.primP N l (clampT T p.1) p.2.1 p.2.2) :
    Measurable (fun p : ℝ × Phase × Phase => e.gP N l (clampT T p.1) p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Phase × Phase => e.hP N l (clampT T p.1) p.2.1 p.2.2) := by
  constructor
  · let f : ℝ × Pos × Phase → Pos → ℝ := fun a v => e.primP N l (clampT T a.1) (a.2.1, v) a.2.2
    have hf : Continuous f.uncurry := by
      have : Continuous fun q : (ℝ × Pos × Phase) × Pos => ((q.1.1, (q.1.2.1, q.2), q.1.2.2) :
          ℝ × Phase × Phase) := by fun_prop
      have h4 := hP.comp this
      simp only [Function.comp_def] at h4
      exact h4
    have h1 := measurable_fderiv_with_param ℝ hf
    have h2 : Measurable fun p : (ℝ × Pos × Phase) × Pos => gradient (f p.1) p.2 := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h1
    have h3 : Measurable fun p : ℝ × Phase × Phase =>
        (((p.1, p.2.1.1, p.2.2), p.2.1.2) : (ℝ × Pos × Phase) × Pos) := by
      have : Continuous fun p : ℝ × Phase × Phase =>
          (((p.1, p.2.1.1, p.2.2), p.2.1.2) : (ℝ × Pos × Phase) × Pos) := by fun_prop
      exact this.measurable
    have h5 := h2.comp h3
    unfold PairEnv.gP gradV
    exact h5
  · let f : ℝ × Pos × Phase → Pos → ℝ := fun a x => e.primP N l (clampT T a.1) (x, a.2.1) a.2.2
    have hf : Continuous f.uncurry := by
      have : Continuous fun q : (ℝ × Pos × Phase) × Pos => ((q.1.1, (q.2, q.1.2.1), q.1.2.2) :
          ℝ × Phase × Phase) := by fun_prop
      have h4 := hP.comp this
      simp only [Function.comp_def] at h4
      exact h4
    have h1 := measurable_fderiv_with_param ℝ hf
    have h2 : Measurable fun p : (ℝ × Pos × Phase) × Pos => gradient (f p.1) p.2 := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h1
    have h3 : Measurable fun p : ℝ × Phase × Phase =>
        (((p.1, p.2.1.2, p.2.2), p.2.1.1) : (ℝ × Pos × Phase) × Pos) := by
      have : Continuous fun p : ℝ × Phase × Phase =>
          (((p.1, p.2.1.2, p.2.2), p.2.1.1) : (ℝ × Pos × Phase) × Pos) := by fun_prop
      exact this.measurable
    have h5 := h2.comp h3
    unfold PairEnv.hP gradX
    exact h5

/-- **`R` is measurable, deterministic part** (B.2.1): for `tl` continuous on `[0, T] × Config N`,
a jointly continuous flow `Ψ` with `Ψ_0 = id`, a continuous particle field, a `𝒢fun` with measurable
membership, `P^m, B^m` jointly continuous with clamped time, `B_i` measurable, `E` continuous and
the cutoff of `eq:inverse` continuous in `Z`, the function `R = logR` is measurable.  At the regular
points (`t ∈ (0, T)`) `R = min(R', M)` with `R'` built from the time-clamped `tl`, which is
measurable term by term. -/
theorem PairEnv.measAux_measurable_logR_of (e : PairEnv) {Cb cc : ℝ} {N : ℕ} {T M₀ M : ℝ}
    (hT : 0 ≤ T) {tl Ψ : ℝ → Config N → Config N} {𝒢fun : ℝ → Config N → Finset (Fin N)}
    (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2)
      (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N))))
    (hΨ0 : ∀ Z, Ψ 0 Z = Z) (hΨc : Continuous (Function.uncurry Ψ))
    (hF : Continuous (particleField e.Kε : Config N → Config N))
    (h𝒢 : ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ 𝒢fun q.1 q.2})
    (hP : Continuous fun p : ℝ × Phase × Phase =>
      e.primP N (mLong e.β e.κ N) (clampT T p.1) p.2.1 p.2.2)
    (hB : Continuous fun p : ℝ × Phase × Phase =>
      e.primB N (mLong e.β e.κ N) (clampT T p.1) p.2.1 p.2.2)
    (hBi : ∀ i, Measurable fun q : ℝ × Config N => e.Bi Cb N q.1 q.2 i)
    (hE : Continuous fun p : ℝ × Pos => selfField e.ω e.f p.1 p.2)
    (hcut : ∀ s, Continuous fun Z : Config N =>
      shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) s Z) :
    Measurable (Function.uncurry (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun)) := by
  obtain ⟨tlc, htlc_def⟩ : ∃ tlc : ℝ → Config N → Config N,
      tlc = fun s Z => tl (clampT T s) Z := ⟨_, rfl⟩
  have htlc : Continuous (fun q : ℝ × Config N => tlc q.1 q.2) := by
    rw [htlc_def]
    exact measAux_continuous_clamp hT htl
  obtain ⟨ev, hev_def⟩ : ∃ ev : ℝ × Config N → Fin N → Pos, ev = fun q i =>
      deriv (fun s => (tlc s (Ψ (s - q.1) q.2) i).2) q.1 -
        selfField e.ω e.f q.1 (tlc q.1 q.2 i).1 := ⟨_, rfl⟩
  obtain ⟨R', hR'_def⟩ : ∃ R' : ℝ × Config N → ℝ, R' = fun q =>
      e.Rlong Cb N (clampT T q.1) (tlc q.1 q.2) (ev q) (𝒢fun (clampT T q.1) (tlc q.1 q.2)) :=
    ⟨_, rfl⟩
  have hR' : Measurable R' := by
    have hcl : Measurable fun q : ℝ × Config N => clampT T q.1 :=
      (continuous_clampT T).measurable.comp measurable_fst
    have hpair : ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
        ((q.1, tlc q.1 q.2 i, tlc q.1 q.2 j) : ℝ × Phase × Phase) := fun i j =>
      (continuous_fst.prodMk (((continuous_apply i).comp htlc).prodMk
        ((continuous_apply j).comp htlc))).measurable
    obtain ⟨mg, mh⟩ := e.measAux_measurable_gP_hP hP
    have mBi : ∀ i, Measurable fun q : ℝ × Config N =>
        e.Bi Cb N (clampT T q.1) (tlc q.1 q.2) i := fun i =>
      (hBi i).comp (f := fun q : ℝ × Config N => (clampT T q.1, tlc q.1 q.2))
        (hcl.prodMk htlc.measurable)
    have mev : ∀ i, Measurable fun q : ℝ × Config N => ev q i := by
      intro i
      rw [hev_def]
      have hc : Continuous (Function.uncurry fun (p : ℝ × Config N) (s : ℝ) =>
          (tlc s (Ψ (s - p.1) p.2) i).2) :=
        continuous_snd.comp ((continuous_apply i).comp (measAux_continuous_pathFamily htlc hΨc))
      have h1 := (measurable_deriv_with_param hc).comp (measurable_id.prodMk measurable_fst)
      have h2 : Measurable fun q : ℝ × Config N => selfField e.ω e.f q.1 (tlc q.1 q.2 i).1 :=
        hE.measurable.comp (measurable_fst.prodMk
          (measurable_fst.comp ((continuous_apply i).comp htlc).measurable))
      exact h1.sub h2
    have m𝒢 : ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ 𝒢fun (clampT T q.1) (tlc q.1 q.2)} :=
      fun i => (h𝒢 i).preimage (hcl.prodMk htlc.measurable)
    rw [hR'_def]
    unfold PairEnv.Rlong
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.ite ((m𝒢 i).inter (m𝒢 j)) measurable_const ?_
    exact (((hB.measurable.comp (hpair i j)).abs).add
      ((mh.comp (hpair i j)).norm.mul (mBi i))).add ((mg.comp (hpair i j)).norm.mul (mev i).norm)
  have heq : ∀ q ∈ e.regSet Cb cc N T M₀ tl Ψ, e.RlongAt Cb N tl Ψ 𝒢fun q.1 q.2 = R' q := by
    intro q hq
    have hq1 : q.1 ∈ Ioo (0 : ℝ) T := hq.1
    have hcl : clampT T q.1 = q.1 := clampT_of_mem (Ioo_subset_Icc_self hq1)
    have htt : tlc q.1 q.2 = tl q.1 q.2 := by
      rw [htlc_def]
      dsimp only
      rw [hcl]
    have hev : (fun i => e.eVelPath (shiftPath Ψ tl q.1 q.2) q.1 i) = ev q := by
      funext i
      have hd : (fun s => (shiftPath Ψ tl q.1 q.2 s i).2) =ᶠ[𝓝 q.1]
          (fun s => (tlc s (Ψ (s - q.1) q.2) i).2) := by
        filter_upwards [Icc_mem_nhds hq1.1 hq1.2] with s hs
        simp only [shiftPath, htlc_def, clampT_of_mem hs]
      rw [hev_def]
      dsimp only
      rw [PairEnv.eVelPath, hd.deriv_eq]
      simp only [shiftPath, sub_self, hΨ0, htt]
    rw [hR'_def]
    simp only [PairEnv.RlongAt, hcl, htt, hev]
  classical
  have e1 : Function.uncurry (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun) =
      fun q => if q ∈ e.regSet Cb cc N T M₀ tl Ψ then min (R' q) M else M := by
    funext q
    simp only [Function.uncurry, PairEnv.logR, Prod.mk.eta]
    split_ifs with h
    · rw [heq q h]
    · rfl
  rw [e1]
  exact Measurable.ite (e.measAux_measurableSet_regSet hT htl hΨc hF hcut)
    (hR'.min measurable_const) measurable_const

/-! ### The analytic inputs for the data of §4 -/

/-- An interval integral `∫_a^b F(p, s) ds` of a jointly measurable integrand is measurable in the
parameter `p` (`StronglyMeasurable.integral_prod_right'` on `Ioc a b` and `Ioc b a`). -/
theorem measAux_measurable_intervalIntegral {X : Type*} [MeasurableSpace X] {F : X → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (a b : ℝ) :
    Measurable fun p => ∫ s in a..b, F p s := by
  have h1 := (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable
  have h2 := (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc b a))).measurable
  exact h1.sub h2

/-- `B_i = ∑_{k≠i} B_{ik}` is measurable in `(t, Z)` for a context with jointly continuous
characteristics: `B_{ik}` is a parametric interval integral of an integrand that is jointly
measurable in `(t, z, z', s)` (an indicator of a closed condition times a continuous function of the
relative position `R_{-s}`). -/
theorem AvgCtx.measAux_measurable_bRow (c : AvgCtx)
    (hφc : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (Cb ε m : ℝ) {N : ℕ}
    (i : Fin N) : Measurable fun q : ℝ × Config N => c.bRow Cb ε m q.1 q.2 i := by
  have hR : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
      ‖c.relPos q.1.1 (-q.2) q.1.2.1 q.1.2.2‖ := by
    have hp : ∀ g : (ℝ × Phase × Phase) × ℝ → Phase, Continuous g →
        Continuous fun q : (ℝ × Phase × Phase) × ℝ => c.φ (q.1.1 + -q.2) q.1.1 (g q) :=
      fun g hg => hφc.comp (((continuous_fst.comp continuous_fst).add continuous_snd.neg).prodMk
        ((continuous_fst.comp continuous_fst).prodMk hg))
    have h1 := hp _ (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have h2 := hp _ (continuous_snd.comp (continuous_snd.comp continuous_fst))
    exact (h1.fst.sub h2.fst).norm
  have hpair : Measurable fun p : ℝ × Phase × Phase => c.bPair Cb ε N m p.1 p.2.1 p.2.2 := by
    unfold AvgCtx.bPair
    refine measurable_const.mul (measAux_measurable_intervalIntegral
      (F := fun (p : ℝ × Phase × Phase) (s : ℝ) =>
        if ‖c.relPos p.1 (-s) p.2.1 p.2.2‖ ≤ 4 * m then
          (ε + ‖c.relPos p.1 (-s) p.2.1 p.2.2‖) ^ (-(2 : ℝ)) else 0) ?_ 0 m)
    exact Measurable.ite (measurableSet_le hR.measurable measurable_const)
      ((measurable_const.add hR.measurable).pow_const _) measurable_const
  unfold AvgCtx.bRow
  refine Finset.measurable_sum _ fun k _ => ?_
  have hik : Measurable fun q : ℝ × Config N => ((q.1, q.2 i, q.2 k) : ℝ × Phase × Phase) :=
    (continuous_fst.prodMk (((continuous_apply i).comp continuous_snd).prodMk
      ((continuous_apply k).comp continuous_snd))).measurable
  have h := hpair.comp hik
  exact h

/-- The cutoff `χ(m max_j B^+_j(Z)/(c ε))` of `eq:inverse` is continuous in `Z` for a context with
jointly continuous characteristics and continuous profile, `ε > 0`, `N ≥ 1`: `B^+_{ik}` is a
parametric interval integral of a continuous integrand, `max_j` is a finite supremum. -/
theorem AvgCtx.measAux_continuous_shiftCutoff (c : AvgCtx)
    (hφc : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (hχc : Continuous c.χ)
    {Cb ε cc m : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    Continuous fun Z : Config N => shiftCutoff c Cb ε cc m s Z := by
  have hR : Continuous fun q : (Phase × Phase) × ℝ => ‖c.relPos s (-q.2) q.1.1 q.1.2‖ := by
    have hp : ∀ g : (Phase × Phase) × ℝ → Phase, Continuous g →
        Continuous fun q : (Phase × Phase) × ℝ => c.φ (s + -q.2) s (g q) := fun g hg =>
      hφc.comp ((continuous_const.add continuous_snd.neg).prodMk (continuous_const.prodMk hg))
    have h1 := hp _ (continuous_fst.comp continuous_fst)
    have h2 := hp _ (continuous_snd.comp continuous_fst)
    exact (h1.fst.sub h2.fst).norm
  have hpair : Continuous fun p : Phase × Phase => c.bPlusPair Cb ε N m s p.1 p.2 := by
    unfold AvgCtx.bPlusPair
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : Phase × Phase) (u : ℝ) => c.χ (‖c.relPos s (-u) p.1 p.2‖ / (4 * m)) *
        (ε ^ 2 + ‖c.relPos s (-u) p.1 p.2‖ ^ 2)⁻¹) ?_ 0 m
    exact (hχc.comp (hR.div_const _)).mul ((continuous_const.add (hR.pow 2)).inv₀ fun q =>
      (add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)).ne')
  have hrow : ∀ j : Fin N, Continuous fun Z : Config N => c.bPlusRow Cb ε m s Z j := by
    intro j
    unfold AvgCtx.bPlusRow
    refine continuous_finsetSum _ fun k _ => ?_
    have h := hpair.comp (f := fun Z : Config N => (Z j, Z k))
      ((continuous_apply j).prodMk (continuous_apply k))
    exact h
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hsup : Continuous fun Z : Config N => ⨆ j, c.bPlusRow Cb ε m s Z j := by
    have := Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
      (fun j _ => hrow j)
    simpa only [Finset.sup'_univ_eq_ciSup] using this
  unfold shiftCutoff
  exact hχc.comp ((continuous_const.mul hsup).div_const _)

/-- The characteristics of the environment of §4 are jointly continuous
(`IsVlasovCharacteristic.continuous`). -/
theorem PairEnv.measAux_continuous_φ {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) :
    Continuous fun p : ℝ × ℝ × Phase => e.sctx.φ p.1 p.2.1 p.2.2 := by
  subst he
  have hω' : ω = 1 ∨ ω = -1 := by
    have := hD.ω_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  exact IsVlasovCharacteristic.continuous hω' hS.sol hS.char

/-- **`P^l, B^l` are jointly continuous with clamped time** (B.2.1; the analogue of
`continuous_primPB_clamp` of rev4 with `g` in place of `f`): for `0 ≤ l < 1`,
`(t, z, z') ↦ P^l(clamp t, z, z')` and `B^l(clamp t, z, z')` are continuous.  Parametric interval
integrals of the jointly continuous representative of `measAux_Ukernel_rep` along the jointly
continuous characteristics (`clamp t + s ∈ [0, T + l]` for `s ∈ [0, l]`). -/
theorem PairEnv.measAux_continuous_primPB_clamp {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) :
    Continuous (fun p : ℝ × Phase × Phase => e.primP N l (clampT T p.1) p.2.1 p.2.2) ∧
      Continuous (fun p : ℝ × Phase × Phase => e.primB N l (clampT T p.1) p.2.1 p.2.2) := by
  obtain ⟨U, hUc, hU⟩ := e.measAux_Ukernel_rep hD hS he hl0 hl1
  have hT := hD.T_pos
  have hφc : Continuous fun p : ℝ × ℝ × Phase => e.φ p.1 p.2.1 p.2.2 :=
    e.measAux_continuous_φ hD hS he
  have hweighted : ∀ w : ℝ → ℝ, Continuous w → Continuous fun p : ℝ × Phase × Phase =>
      ∫ s in (0 : ℝ)..l, w s * e.ctx.Ukernel (e.Ktau N) (clampT T p.1 + s)
        (e.ctx.pathAt (clampT T p.1) s p.2.1) (e.ctx.pathAt (clampT T p.1) s p.2.2) := by
    intro w hw
    let F : ℝ × Phase × Phase → ℝ → ℝ := fun p s => w s *
      U (clampT T p.1 + s) (e.φ (clampT T p.1 + s) (clampT T p.1) p.2.1)
        (e.φ (clampT T p.1 + s) (clampT T p.1) p.2.2)
    have hFc : Continuous (Function.uncurry F) := by
      have ht : Continuous fun q : (ℝ × Phase × Phase) × ℝ => clampT T q.1.1 :=
        (continuous_clampT T).comp (continuous_fst.comp continuous_fst)
      have hts : Continuous fun q : (ℝ × Phase × Phase) × ℝ => clampT T q.1.1 + q.2 :=
        ht.add continuous_snd
      have h1 : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
          e.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.1 :=
        hφc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
          ((clampT T q.1.1 + q.2, clampT T q.1.1, q.1.2.1) : ℝ × ℝ × Phase))
          (hts.prodMk (ht.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))))
      have h2 : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
          e.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.2 :=
        hφc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
          ((clampT T q.1.1 + q.2, clampT T q.1.1, q.1.2.2) : ℝ × ℝ × Phase))
          (hts.prodMk (ht.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))))
      have h3 := hUc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ =>
          ((clampT T q.1.1 + q.2, e.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.1,
            e.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.2) : ℝ × Phase × Phase))
        (hts.prodMk (h1.prodMk h2))
      exact (hw.comp continuous_snd).mul h3
    have e1 : (fun p : ℝ × Phase × Phase =>
        ∫ s in (0 : ℝ)..l, w s * e.ctx.Ukernel (e.Ktau N) (clampT T p.1 + s)
          (e.ctx.pathAt (clampT T p.1) s p.2.1) (e.ctx.pathAt (clampT T p.1) s p.2.2)) =
        fun p => ∫ s in (0 : ℝ)..l, F p s := by
      funext p
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hl0] at hs
      have := clampT_mem hT.le p.1
      have hm : clampT T p.1 + s ∈ Icc (0 : ℝ) (T + l) :=
        ⟨by linarith [this.1, hs.1], by linarith [this.2, hs.2]⟩
      show w s * e.ctx.Ukernel (e.Ktau N) (clampT T p.1 + s) (e.ctx.pathAt (clampT T p.1) s p.2.1)
        (e.ctx.pathAt (clampT T p.1) s p.2.2) = F p s
      rw [hU _ hm]
      rfl
    rw [e1]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 l
  constructor
  · have h := (hweighted (fun s => 1 - s / l) (by fun_prop)).const_mul ((N : ℝ)⁻¹)
    exact h
  · have h := (hweighted (fun _ => 1) continuous_const).const_mul (((N : ℝ) * l)⁻¹)
    simp only [one_mul] at h
    exact h

end CoulombCutoff
