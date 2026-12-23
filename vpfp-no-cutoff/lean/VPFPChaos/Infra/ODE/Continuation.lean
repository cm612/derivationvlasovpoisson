module

public import VPFPChaos.Infra.ODE.Uniqueness

/-!
# From phase-space ODE solutions to particle solutions; positivity of the lifetime

An ODE solution `S` of `partField` on `[0,T]` (with `S 0 = z0`, staying in `𝒪`, and `w(0) = 0`)
gives the particle solution `configOf S t i = (X_i(t), Y_i(t) + c w_i(t))` (C4). This file
proves the converse translation `isParticleSol_of_ode` and the positivity of the lifetime
(`particle_lifetime_pos`, used for `lifetime_pos`).

Main declarations: `configOf`, `isParticleSol_of_ode`, `particle_lifetime_pos`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

/-- The configuration of a phase-space state: `configOf S t i = (X_i, Y_i + c w_i(t))`. -/
noncomputable def configOf (I : Interaction) (N : ℕ) (w : Fin N → C(ℝ≥0, Pos))
    (S : ℝ → Config N) (t : ℝ) : Config N :=
  fun i => ((S t i).1, (S t i).2 + Real.sqrt (2 * I.σ) • noiseAt (w i) t)

/-- An ODE solution of `partField` on `[0,T]` from `z0`, staying in `𝒪`, gives a particle solution
when the noise starts at `0` (`w i 0 = 0`, the Brownian start; C3). -/
theorem isParticleSol_of_ode (I : Interaction) {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    (hw0 : ∀ i, w i 0 = 0) {z0 : Config N} {T : ℝ≥0} {S : ℝ → Config N}
    (hS0 : S 0 = z0) (hcol : ∀ t ∈ Icc (0 : ℝ) T, S t ∈ collisionFree I.geom N)
    (hder : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt S (partField I N w t (S t)) (Icc (0 : ℝ) T) t) :
    IsParticleSol I w z0 T (configOf I N w S) := by
  have hScont : ContinuousOn S (Icc (0 : ℝ) T) := fun t ht => (hder t ht).continuousWithinAt
  have hcontS : ∀ i, ContinuousOn (fun s => (S s i).1) (Icc (0 : ℝ) T) := fun i =>
    continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hScont)
  have hcontV : ∀ i, ContinuousOn (fun s => (configOf I N w S s i).2) (Icc (0 : ℝ) T) := by
    intro i
    refine ContinuousOn.add (continuous_snd.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hScont)) ?_
    exact ((continuous_const (y := Real.sqrt (2 * I.σ))).smul
      ((w i).continuous.comp continuous_real_toNNReal)).continuousOn
  have hcontF : ∀ i, ContinuousOn (fun s => force I N (configOf I N w S s) i) (Icc (0 : ℝ) T) := by
    intro i
    have hpos : ∀ s ∈ Icc (0 : ℝ) T, ∀ j, (configOf I N w S s j).1 = (S s j).1 := fun _ _ _ => rfl
    have hF : ContinuousOn (fun s => force I N (S s) i) (Icc (0 : ℝ) T) :=
      (continuous_apply i).comp_continuousOn
        ((force_contDiffOn I N).continuousOn.comp hScont (fun s hs => hcol s hs))
    refine hF.congr fun s hs => force_congr_pos (fun j => hpos s hs j) i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity of the configuration path
    refine continuousOn_pi.2 fun i => ContinuousOn.prodMk (hcontS i) ?_
    exact (hcontV i).congr fun s _ => rfl
  · -- start
    funext i
    have hn : noiseAt (w i) 0 = 0 := by simp [noiseAt, hw0]
    simp [configOf, hS0, hn]
  · -- collision-free
    intro t ht i j hij
    simpa [configOf] using hcol t ht i j hij
  · -- integrability of the force
    intro i
    exact (hcontF i).intervalIntegrable_of_Icc (by exact_mod_cast T.2)
  · -- positions
    intro i t ht
    have hder' : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivAt (fun s => (S s i).1) ((configOf I N w S x i).2) x := by
      intro x hx
      have hxI : Icc (0 : ℝ) T ∈ 𝓝 x :=
        Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 ht.2)
      have hd := (hder x ⟨hx.1.le, (hx.2.trans_le ht.2).le⟩).hasDerivAt hxI
      exact (hasDerivAt_pi.1 hd i).fst
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hcontS i |>.mono (Icc_subset_Icc le_rfl ht.2))
      hder' ((hcontV i).mono (by rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)
        |>.intervalIntegrable)
    show (S t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (configOf I N w S s i).2
    rw [hint, hS0]
    abel
  · -- velocities
    intro i t ht
    have hder' : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivAt (fun s => (S s i).2) (force I N (S x) i) x := by
      intro x hx
      have hxI : Icc (0 : ℝ) T ∈ 𝓝 x :=
        Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 ht.2)
      have hd := (hder x ⟨hx.1.le, (hx.2.trans_le ht.2).le⟩).hasDerivAt hxI
      exact (hasDerivAt_pi.1 hd i).snd
    have hcontFS : ContinuousOn (fun s => force I N (S s) i) (uIcc (0 : ℝ) t) := by
      rw [Set.uIcc_of_le ht.1]
      exact (continuous_apply i).comp_continuousOn
        ((force_contDiffOn I N).continuousOn.comp (hScont.mono (Icc_subset_Icc le_rfl ht.2))
          (fun s hs => hcol s ⟨hs.1, hs.2.trans ht.2⟩))
    have hcontV2 : ContinuousOn (fun s => (S s i).2) (Icc (0 : ℝ) t) :=
      continuous_snd.comp_continuousOn
        ((continuous_apply i).comp_continuousOn (hScont.mono (Icc_subset_Icc le_rfl ht.2)))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcontV2
      hder' hcontFS.intervalIntegrable
    have hcongrF : (∫ s in (0 : ℝ)..t, force I N (configOf I N w S s) i)
        = ∫ s in (0 : ℝ)..t, force I N (S s) i :=
      intervalIntegral.integral_congr fun s _ => force_congr_pos (fun _ => rfl) i
    show (S t i).2 + Real.sqrt (2 * I.σ) • noiseAt (w i) t
      = (z0 i).2 + (∫ s in (0 : ℝ)..t, force I N (configOf I N w S s) i)
        + Real.sqrt (2 * I.σ) • noiseAt (w i) t
    rw [hcongrF, hint, hS0]
    abel

/-- Local existence gives a positive lifetime on the collision-free set (decision C4): from any
`z0 ∈ 𝒪`, with Brownian noise starting at `0`, a particle solution exists on a positive interval.
The hypothesis `w i 0 = 0` is needed: the velocity equation at time `0` forces it. -/
theorem particle_lifetime_pos (I : Interaction) {N : ℕ} (z0 : Config N)
    (hz0 : z0 ∈ collisionFree I.geom N) (w : Fin N → C(ℝ≥0, Pos)) (hw0 : ∀ i, w i 0 = 0) :
    0 < lifetime I w z0 := by
  obtain ⟨h, hpos, S, hS0, hmem⟩ := exists_local_partSol I N w 0 z0 hz0
  set T : ℝ≥0 := Real.toNNReal h with hT
  have hTc : (T : ℝ) = h := Real.coe_toNNReal h hpos.le
  have hIcc : Icc (0 : ℝ) T = Icc 0 (0 + h) := by rw [hTc, zero_add]
  have hIso : IsParticleSol I w z0 T (configOf I N w S) := by
    refine isParticleSol_of_ode I hw0 hS0 (fun t ht => (hmem t (by rwa [hIcc] at ht)).1)
      (fun t ht => ?_)
    rw [hIcc]
    exact (hmem t (by rwa [hIcc] at ht)).2
  have hex : ∃ Z : ℝ → Config N, IsParticleSol I w z0 T Z := ⟨_, hIso⟩
  have hle : (T : ℝ≥0∞) ≤ lifetime I w z0 := le_iSup_of_le T (le_iSup_of_le hex le_rfl)
  have hTpos : (0 : ℝ≥0∞) < T := ENNReal.coe_pos.2 (Real.toNNReal_pos.2 hpos)
  exact lt_of_lt_of_le hTpos hle

/-- Time-uniform local existence. For a compact set `L ⊆ 𝒪` and a time bound `Tm`, there is one
step `h > 0` such that from every start `x0 ∈ L` at every time `τ ∈ [0, Tm]` the particle ODE has a
solution on `[τ, τ + h]` staying in `𝒪`. The constants come from the compact set
`cthickening δ L ⊆ 𝒪`, on which the field is Lipschitz (uniformly in time) and bounded. -/
theorem exists_uniform_step (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos))
    {L : Set (Config N)} (hL : IsCompact L) (hLO : L ⊆ collisionFree I.geom N) (Tm : ℝ) :
    ∃ h : ℝ, 0 < h ∧ ∀ τ ∈ Icc (0 : ℝ) Tm, ∀ x0 ∈ L, ∃ S : ℝ → Config N, S τ = x0 ∧
      ∀ t ∈ Icc τ (τ + h), S t ∈ collisionFree I.geom N ∧
        HasDerivWithinAt S (partField I N w t (S t)) (Icc τ (τ + h)) t := by
  obtain ⟨δ, hδ, hsub⟩ := hL.exists_cthickening_subset_open (isOpen_collisionFree I.geom N) hLO
  set K0 : Set (Config N) := cthickening δ L with hK0def
  have hK0 : IsCompact K0 := hL.cthickening
  have hK0sub : K0 ⊆ collisionFree I.geom N := hsub
  obtain ⟨M, hM⟩ := partField_lipschitzOn I N w hK0 hK0sub
  have hcont := partField_continuousOn I N w
  have hI : IsCompact (Icc (0 : ℝ) (Tm + 1) ×ˢ K0) := isCompact_Icc.prod hK0
  have hcontK : ContinuousOn (fun p : ℝ × Config N => partField I N w p.1 p.2)
      (Icc (0 : ℝ) (Tm + 1) ×ˢ K0) :=
    hcont.mono fun p hp => ⟨mem_univ _, hK0sub hp.2⟩
  obtain ⟨Cb, hCb⟩ := hI.exists_bound_of_continuousOn hcontK
  set Cb' : ℝ := max Cb 0 with hCb'
  have hCb'0 : 0 ≤ Cb' := le_max_right _ _
  set h : ℝ := min 1 ((δ / 2) / (Cb' + 1)) with hh
  have hpos : 0 < h := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhb : h ≤ (δ / 2) / (Cb' + 1) := min_le_right _ _
  have hCh : Cb' * h ≤ δ / 2 := by
    have h1 : Cb' * h ≤ Cb' * ((δ / 2) / (Cb' + 1)) :=
      mul_le_mul_of_nonneg_left hhb hCb'0
    have h2 : Cb' * ((δ / 2) / (Cb' + 1)) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  refine ⟨h, hpos, fun τ hτ x0 hx0 => ?_⟩
  set a' : ℝ≥0 := Real.toNNReal δ with ha'
  set r' : ℝ≥0 := Real.toNNReal (δ / 2) with hr'
  set L' : ℝ≥0 := Real.toNNReal Cb' with hL'
  have ha'c : (a' : ℝ) = δ := Real.coe_toNNReal _ hδ.le
  have hr'c : (r' : ℝ) = δ / 2 := Real.coe_toNNReal _ (by linarith)
  have hL'c : (L' : ℝ) = Cb' := Real.coe_toNNReal _ hCb'0
  have hball : closedBall x0 δ ⊆ K0 := closedBall_subset_cthickening hx0 δ
  let t₀ : Icc τ (τ + h) := ⟨τ, left_mem_Icc.2 (by linarith)⟩
  have hf : IsPicardLindelof (fun t x => partField I N w t x) t₀ x0 a' r' L' M :=
    { lipschitzOnWith := fun t _ => by
        rw [ha'c]
        exact (hM t).mono hball
      continuousOn := fun x hx => by
        rw [ha'c] at hx
        have hxc : x ∈ collisionFree I.geom N := hK0sub (hball hx)
        have : ContinuousOn (fun t : ℝ => ((t, x) : ℝ × Config N)) (Icc τ (τ + h)) :=
          continuousOn_id.prodMk continuousOn_const
        exact (hcont.comp this fun t _ => ⟨mem_univ _, hxc⟩)
      norm_le := fun t ht x hx => by
        rw [ha'c] at hx
        have htI : t ∈ Icc (0 : ℝ) (Tm + 1) := ⟨by linarith [hτ.1, ht.1], by linarith [hτ.2, ht.2, hh1]⟩
        have := hCb (t, x) ⟨htI, hball hx⟩
        rw [hL'c]
        exact this.trans (le_max_left _ _)
      mul_max_le := by
        rw [ha'c, hr'c, hL'c]
        have hmax : max (τ + h - τ) (τ - τ) = h := by
          simp only [add_sub_cancel_left, sub_self]
          exact max_eq_left hpos.le
        rw [hmax]
        linarith }
  obtain ⟨α, hα0, hαmem, hαd⟩ :=
    exists_sol_mem_ball t₀ x0 x0 hf (mem_closedBall_self (by rw [hr'c]; linarith))
  refine ⟨α, by simpa [t₀] using hα0, fun t ht => ⟨?_, ?_⟩⟩
  · exact hK0sub (hball (by rw [← ha'c]; exact hαmem t ht))
  · exact hαd t ht

/-- Gluing at the junction `S`: a function equal to `f` on `[0,S]` and to `g` on `[S,S+h]` has
derivative `D t` within `[0,S+h]` wherever `f` and `g` have derivative `D t` on their pieces. -/
theorem glue_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {D : ℝ → E} {S h : ℝ} (hS : 0 ≤ S) (hh : 0 ≤ h) (hfg : f S = g S)
    (hf : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt f (D t) (Icc (0 : ℝ) S) t)
    (hg : ∀ t ∈ Icc S (S + h), HasDerivWithinAt g (D t) (Icc S (S + h)) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (S + h)) :
    HasDerivWithinAt (fun u => if u ≤ S then f u else g u) (D t) (Icc (0 : ℝ) (S + h)) t := by
  set G : ℝ → E := fun u => if u ≤ S then f u else g u with hG
  have hGA : ∀ u ∈ Icc (0 : ℝ) S, G u = f u := fun u hu => if_pos hu.2
  have hGB : ∀ u ∈ Icc S (S + h), G u = g u := fun u hu => by
    by_cases hu' : u ≤ S
    · have hus : u = S := le_antisymm hu' hu.1
      rw [hus]
      show (if S ≤ S then f S else g S) = g S
      rw [if_pos le_rfl, hfg]
    · exact if_neg hu'
  have hA : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt G (D t) (Icc (0 : ℝ) S) t := fun t ht =>
    (hf t ht).congr hGA (hGA t ht)
  have hB : ∀ t ∈ Icc S (S + h), HasDerivWithinAt G (D t) (Icc S (S + h)) t := fun t ht =>
    (hg t ht).congr hGB (hGB t ht)
  rcases lt_trichotomy t S with htS | htS | htS
  · have hnb : Icc (0 : ℝ) S ∈ 𝓝[Icc (0 : ℝ) (S + h)] t := by
      apply mem_nhdsWithin.2
      exact ⟨Iio S, isOpen_Iio, htS, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
    exact (hA t ⟨ht.1, htS.le⟩).mono_of_mem_nhdsWithin hnb
  · have hu := (hA S ⟨hS, le_rfl⟩).union (hB S ⟨le_rfl, by linarith⟩)
    rw [Icc_union_Icc_eq_Icc hS (by linarith)] at hu
    rw [htS]
    exact hu
  · have hnb : Icc S (S + h) ∈ 𝓝[Icc (0 : ℝ) (S + h)] t := by
      apply mem_nhdsWithin.2
      exact ⟨Ioi S, isOpen_Ioi, htS, fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩
    exact (hB t ⟨htS.le, ht.2⟩).mono_of_mem_nhdsWithin hnb

/-- The phase state at time `t` of a configuration (`Y ↦ Y - c w(t)`, C4). -/
noncomputable def phaseAt (I : Interaction) (N : ℕ) (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ)
    (x : Config N) : Config N :=
  fun i => ((x i).1, (x i).2 - Real.sqrt (2 * I.σ) • noiseAt (w i) t)

theorem continuous_phaseAt (I : Interaction) (N : ℕ) (w : Fin N → C(ℝ≥0, Pos)) :
    Continuous (fun p : ℝ × Config N => phaseAt I N w p.1 p.2) := by
  refine continuous_pi fun i => ?_
  show Continuous (fun p : ℝ × Config N =>
    ((p.2 i).1, (p.2 i).2 - Real.sqrt (2 * I.σ) • noiseAt (w i) p.1))
  have hn : Continuous (fun p : ℝ × Config N => noiseAt (w i) p.1) :=
    ((w i).continuous.comp continuous_real_toNNReal).comp continuous_fst
  exact (continuous_fst.comp ((continuous_apply i).comp continuous_snd)).prodMk
    ((continuous_snd.comp ((continuous_apply i).comp continuous_snd)).sub
      ((continuous_const (y := Real.sqrt (2 * I.σ))).smul hn))

/-- The lifetime is not reached inside a compact subset of `𝒪` (decision C4). If the lifetime is
finite and `T₀` lies below it, there is a time `T ∈ [T₀, ξ)` at which every particle solution is
outside `K`. Proof: the uniform step `h` of `exists_uniform_step` (over the compact set of phase
states of `K` at the times in `[0, ξ + 1]`) lets any solution in `K` at time `S` be glued to a
local solution on `[S, S+h]`; with `S < ξ < S + h` this contradicts the definition of `ξ`. -/
theorem particle_lifetime_exit (I : Interaction) {N : ℕ} (z0 : Config N) (w : Fin N → C(ℝ≥0, Pos))
    (hw0 : ∀ i, w i 0 = 0) (hfin : lifetime I w z0 ≠ ⊤) {K : Set (Config N)} (hK : IsCompact K)
    (hKO : K ⊆ collisionFree I.geom N) (T₀ : ℝ≥0) (hT₀ : (T₀ : ℝ≥0∞) < lifetime I w z0) :
    ∃ T : ℝ≥0, (T₀ : ℝ≥0∞) ≤ T ∧ (T : ℝ≥0∞) < lifetime I w z0 ∧
      ∀ Z : ℝ → Config N, IsParticleSol I w z0 T Z →
        ∃ t ∈ Set.Icc (T₀ : ℝ) T, Z t ∉ K := by
  set ξ := lifetime I w z0 with hξdef
  have hξne : ξ ≠ ⊤ := hfin
  set ξr : ℝ := ξ.toReal with hξr
  have hT₀r : (T₀ : ℝ) < ξr := by
    have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hξne).2 hT₀
    rwa [ENNReal.coe_toReal] at this
  set Tm : ℝ := ξr + 1 with hTm
  set P : Set (Config N) :=
    (fun p : ℝ × Config N => phaseAt I N w p.1 p.2) '' (Icc (0 : ℝ) Tm ×ˢ K) with hP
  have hPc : IsCompact P := (isCompact_Icc.prod hK).image (continuous_phaseAt I N w)
  have hPO : P ⊆ collisionFree I.geom N := by
    rintro _ ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩ i j hij
    exact hKO hx i j hij
  obtain ⟨h, hpos, hstep⟩ := exists_uniform_step I w hPc hPO Tm
  set S : ℝ := max (T₀ : ℝ) (ξr - h / 2) with hSdef
  have hT₀S : (T₀ : ℝ) ≤ S := le_max_left _ _
  have hS0 : 0 ≤ S := le_trans T₀.2 hT₀S
  have hSlt : S < ξr := max_lt hT₀r (by linarith)
  have hSh : ξr < S + h := by
    rcases le_total (T₀ : ℝ) (ξr - h / 2) with hc | hc
    · rw [hSdef, max_eq_right hc]
      linarith
    · rw [hSdef, max_eq_left hc]
      linarith
  have hSTm : S ≤ Tm := by linarith
  set TS : ℝ≥0 := Real.toNNReal S with hTS
  have hTSr : (TS : ℝ) = S := Real.coe_toNNReal S hS0
  have hTSlt : (TS : ℝ≥0∞) < ξ := by
    refine (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hξne).1 ?_
    rw [ENNReal.coe_toReal, hTSr]
    exact hSlt
  have hT₀TS : (T₀ : ℝ≥0∞) ≤ TS := by
    refine ENNReal.coe_le_coe.2 ?_
    exact NNReal.coe_le_coe.1 (by rw [hTSr]; exact hT₀S)
  refine ⟨TS, hT₀TS, hTSlt, fun Z hZ => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hZS : Z S ∈ K := hcon S (by rw [hTSr]; exact ⟨hT₀S, le_rfl⟩)
  have hphS : phaseOf I N w Z S ∈ P := ⟨(S, Z S), ⟨⟨hS0, hSTm⟩, hZS⟩, rfl⟩
  obtain ⟨S₂, hS₂S, hS₂d⟩ := hstep S ⟨hS0, hSTm⟩ (phaseOf I N w Z S) hphS
  have hn0 : ∀ i, noiseAt (w i) 0 = 0 := fun i => by
    unfold noiseAt
    rw [Real.toNNReal_zero, hw0]
  have hd0 : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt (phaseOf I N w Z)
      (partField I N w t (phaseOf I N w Z t)) (Icc (0 : ℝ) S) t := by
    intro t ht
    have := phaseOf_hasDerivWithinAt hZ (t := t) (by rw [hTSr]; exact ht)
    rwa [hTSr] at this
  have hcolZ : ∀ t ∈ Icc (0 : ℝ) S, phaseOf I N w Z t ∈ collisionFree I.geom N := by
    intro t ht i j hij
    exact hZ.mem_collisionFree t (by rw [hTSr]; exact ht) i j hij
  set G : ℝ → Config N := fun u => if u ≤ S then phaseOf I N w Z u else S₂ u with hG
  have hGS2 : ∀ t ∈ Icc S (S + h), G t = S₂ t := by
    intro t ht
    by_cases htS : t ≤ S
    · have ht' : t = S := le_antisymm htS ht.1
      rw [ht']
      show (if S ≤ S then phaseOf I N w Z S else S₂ S) = S₂ S
      rw [if_pos le_rfl, hS₂S]
    · exact if_neg htS
  have hGZ : ∀ t ∈ Icc (0 : ℝ) S, G t = phaseOf I N w Z t := fun t ht => if_pos ht.2
  have hf : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt (phaseOf I N w Z)
      (partField I N w t (G t)) (Icc (0 : ℝ) S) t := fun t ht => by
    rw [hGZ t ht]
    exact hd0 t ht
  have hg : ∀ t ∈ Icc S (S + h), HasDerivWithinAt S₂
      (partField I N w t (G t)) (Icc S (S + h)) t := fun t ht => by
    rw [hGS2 t ht]
    exact (hS₂d t ht).2
  have hGd : ∀ t ∈ Icc (0 : ℝ) (S + h), HasDerivWithinAt G
      (partField I N w t (G t)) (Icc (0 : ℝ) (S + h)) t := fun t ht =>
    glue_hasDerivWithinAt hS0 (by linarith) hS₂S.symm hf hg ht
  have hcolG : ∀ t ∈ Icc (0 : ℝ) (S + h), G t ∈ collisionFree I.geom N := by
    intro t ht
    by_cases htS : t ≤ S
    · rw [show G t = phaseOf I N w Z t from if_pos htS]
      exact hcolZ t ⟨ht.1, htS⟩
    · rw [show G t = S₂ t from if_neg htS]
      exact (hS₂d t ⟨by linarith [not_le.1 htS], ht.2⟩).1
  have hG0 : G 0 = z0 := by
    rw [hGZ 0 ⟨le_rfl, hS0⟩]
    funext i
    simp [phaseOf, hZ.start, hn0 i]
  set TT : ℝ≥0 := Real.toNNReal (S + h) with hTT
  have hTTr : (TT : ℝ) = S + h := Real.coe_toNNReal _ (by linarith)
  have hIso : IsParticleSol I w z0 TT (configOf I N w G) := by
    refine isParticleSol_of_ode I hw0 hG0 ?_ ?_
    · intro t ht
      exact hcolG t (by rwa [hTTr] at ht)
    · intro t ht
      rw [hTTr] at ht ⊢
      exact hGd t ht
  have hex : ∃ Z' : ℝ → Config N, IsParticleSol I w z0 TT Z' := ⟨_, hIso⟩
  have hle : (TT : ℝ≥0∞) ≤ lifetime I w z0 := le_iSup_of_le TT (le_iSup_of_le hex le_rfl)
  have hlt : ξ < (TT : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hξne).2 (by rw [hTTr]; exact hSh)
  exact lt_irrefl _ (lt_of_lt_of_le hlt hle)

end VPFPChaos
