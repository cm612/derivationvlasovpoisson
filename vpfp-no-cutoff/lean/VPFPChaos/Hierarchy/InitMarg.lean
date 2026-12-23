module

public import VPFPChaos.Hierarchy.Density

/-!
# Initial marginal and exchangeability of `nuH` (blueprint D1, plus the frame-at-any-label addition)

* `initMarg`: the first `k` particles of the retained initial law `nuH` on `{¬Disc}`.
* `muK_zero_le`: at time `0` the unnormalised law `muK` is dominated by `initMarg` (the clock factor
  is `1` at `t = 0` and `ζ_1 > 0` forces the initial state to be retained).
* `nuH_exchangeable`: `nuH` is invariant under relabelling of the particles by a permutation that fixes
  the first label.
* `nuH_frame_relabel`: the frame centred at any label `i` (`nuHAt`), relabelled by a permutation `π`
  with `π 0 = i`, is again `nuH`. This is the form used by the `dual_relabel` step of STOPS; the marks
  `(Y, B_0)` are not moved by the relabelling.

Main declarations: `initMarg`, `muK_zero_le`, `nuH_exchangeable`, `nuH_frame_relabel`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology VPFPChaos.Dynkin VPFPChaos
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Hierarchy

/-- The frame centred at label `i`: the same data with the centre `z_i` instead of `z_0`. -/
noncomputable def thetaInitAt (I : Interaction) (N : ℕ) (i : Fin N) (z : Config N) (Y B0 : Pos) :
    Config N :=
  if I.geom = .torus then z else fun j => ((z j).1 - (z i).1 + Y, (z j).2 + B0)

/-- The law `nuH` in the frame centred at label `i`. -/
noncomputable def nuHAt (I : Interaction) (N : ℕ) (i : Fin N) (μN : Measure (Config N)) (ρ0 : ℝ) :
    Measure (UH N) :=
  ((μN.restrict {z | ∀ j, ‖(z j).1‖ ≤ ρ0}).prod (unifBall.prod unifBall)).map
    (fun q => (thetaInitAt I N i q.1 q.2.1 q.2.2, B0eff I.geom q.2.2))

theorem thetaInit_eq_thetaInitAt (I : Interaction) (N : ℕ) [NeZero N] (z : Config N) (Y B0 : Pos) :
    thetaInit I N z Y B0 = thetaInitAt I N (i0 N) z Y B0 := by
  unfold thetaInit thetaInitAt
  by_cases hT : I.geom = .torus
  · simp [hT]
  · simp only [if_neg hT, dif_pos (Nat.pos_of_neZero N)]
    rfl

theorem nuH_eq_nuHAt (I : Interaction) (N : ℕ) [NeZero N] (μN : Measure (Config N)) (ρ0 : ℝ) :
    nuH I N μN ρ0 = nuHAt I N (i0 N) μN ρ0 := by
  unfold nuH nuHAt
  congr 1
  funext q
  rw [thetaInit_eq_thetaInitAt]

theorem thetaInit_relabel (I : Interaction) (N : ℕ) [NeZero N] (π : Equiv.Perm (Fin N)) (i : Fin N)
    (hπ : π (i0 N) = i) (z : Config N) (Y B0 : Pos) :
    (fun j => thetaInitAt I N i z Y B0 (π j)) = thetaInit I N (fun j => z (π j)) Y B0 := by
  unfold thetaInitAt thetaInit
  by_cases hT : I.geom = .torus
  · simp [hT]
  · simp only [if_neg hT, dif_pos (Nat.pos_of_neZero N)]
    funext j
    have h0 : (0 : Fin N) = i0 N := rfl
    simp [h0, hπ]


theorem measurable_thetaInitAt (I : Interaction) (N : ℕ) (i : Fin N) :
    Measurable (fun q : Config N × (Pos × Pos) => thetaInitAt I N i q.1 q.2.1 q.2.2) := by
  unfold thetaInitAt
  by_cases hg : I.geom = .torus
  · simp only [if_pos hg]; exact measurable_fst
  · simp only [if_neg hg]
    have hpos1 : ∀ j : Fin N, Measurable fun q : Config N × (Pos × Pos) => (q.1 j).1 :=
      fun j => measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)
    have hpos2 : ∀ j : Fin N, Measurable fun q : Config N × (Pos × Pos) => (q.1 j).2 :=
      fun j => measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)
    refine measurable_pi_iff.2 fun j => Measurable.prodMk ?_ ?_
    · exact (((hpos1 j).sub (hpos1 i)).add (measurable_fst.comp measurable_snd))
    · exact (hpos2 j).add (measurable_snd.comp measurable_snd)

theorem measurableSet_good_positions (ρ0 : ℝ) (N : ℕ) :
    MeasurableSet {z : Config N | ∀ j, ‖(z j).1‖ ≤ ρ0} := by
  have : {z : Config N | ∀ j, ‖(z j).1‖ ≤ ρ0} = ⋂ j : Fin N, {z : Config N | ‖(z j).1‖ ≤ ρ0} := by
    ext z; simp
  rw [this]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le ((measurable_fst.comp (measurable_pi_apply j)).norm) measurable_const

/-- The product law `μ_N ⊗ unif ⊗ unif` restricted to the good positions is invariant under
relabelling the particles by a permutation (for `μ_N = μ_1^{⊗N}`). -/
theorem restrict_perm_invariant (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (ρ0 : ℝ) (N : ℕ)
    (π : Equiv.Perm (Fin N)) :
    ((Measure.pi fun _ : Fin N => μ1).restrict {z : Config N | ∀ j, ‖(z j).1‖ ≤ ρ0}).map
      (fun z : Config N => fun j => z (π j)) =
    (Measure.pi fun _ : Fin N => μ1).restrict {z : Config N | ∀ j, ‖(z j).1‖ ≤ ρ0} := by
  set μ : Measure (Config N) := Measure.pi fun _ : Fin N => μ1 with hμ
  set B : Set (Config N) := {z : Config N | ∀ j, ‖(z j).1‖ ≤ ρ0} with hBdef
  have hMP : MeasurePreserving (fun z : Config N => fun j => z (π j)) μ μ := by
    have := measurePreserving_piCongrLeft (fun _ : Fin N => μ1) π.symm
    have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) π.symm) =
        fun z : Config N => fun j => z (π j) := by
      funext z j
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [← hfun]
    exact this
  have hRm : Measurable (fun z : Config N => fun j => z (π j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (π j)
  have hBinv : (fun z : Config N => fun j => z (π j)) ⁻¹' B = B := by
    ext z
    simp only [mem_preimage, hBdef, mem_setOf_eq]
    exact ⟨fun h j => by simpa using h (π.symm j), fun h j => h (π j)⟩
  have hBm : MeasurableSet B := measurableSet_good_positions ρ0 N
  ext s hs
  rw [Measure.map_apply hRm hs, Measure.restrict_apply (hRm hs), Measure.restrict_apply hs]
  have hpre : (fun z : Config N => fun j => z (π j)) ⁻¹' s ∩ B =
      (fun z : Config N => fun j => z (π j)) ⁻¹' (s ∩ B) := by
    rw [Set.preimage_inter, hBinv]
  rw [hpre, hMP.measure_preimage (hs.inter hBm).nullMeasurableSet]


/-- Positive clock at time `0` forces the initial state to be retained (not in `Disc`). -/
theorem not_disc_of_zeta1_pos (N : ℕ) [NeZero N] (ε A0 A M : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N)
    (h : 0 < zeta1 N ε A0 A M G Zr p) : ¬ Disc G N A0 (Zr 0 p) := by
  unfold zeta1 at h
  split_ifs at h with hd
  · simp at h
  · exact fun hD => hd (Or.inl hD)

/-- **Initial marginal.** Law of the first `k` particles of `nuH` on the retained set `{¬Disc}`. -/
noncomputable def initMarg (I : Interaction) (N : ℕ) [NeZero N] (A0 : ℝ) {k : ℕ} (hk : k ≤ N)
    (μN : Measure (Config N)) (ρ0 : ℝ) : Measure (Fin k → Phase) :=
  ((nuH I N μN ρ0).restrict {u | ¬ Disc I.geom N A0 u.1}).map (fun u i => u.1 (Fin.castLE hk i))

/-- **`muK` at time zero is dominated by the initial marginal.** -/
theorem muK_zero_le (I : Interaction) (N : ℕ) [NeZero N] {Kt : Pos → Pos} {A0 A M Cs : ℝ}
    {ν : Measure (UH N)} {W : Measure C(ℝ≥0, Pos)} {Zr : ℝ≥0 → Samp (UH N) N → Config N}
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr) (hW : IsWienerMeasure W)
    {μN : Measure (Config N)} {ρ0 : ℝ} (hν : ν = nuH I N μN ρ0) {k : ℕ} (hk : k ≤ N) :
    muK N I.ε A0 A M Cs I.geom ν W Zr hk 0 ≤ initMarg I N A0 hk μN ρ0 := by
  haveI := hW.isProbabilityMeasure
  have hF : Measurable (fun p : Samp (UH N) N => p.1) := measurable_fst
  have hG : Measurable (fun u : UH N => fun i : Fin k => u.1 (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (Fin.castLE hk i)).comp measurable_fst
  have hD0 : MeasurableSet {z : Config N | ¬ Disc I.geom N A0 z} :=
    (disc_isClosed I.geom N A0).measurableSet.compl
  have hD : MeasurableSet {u : UH N | ¬ Disc I.geom N A0 u.1} := measurable_fst hD0
  have hS : MeasurableSet {p : Samp (UH N) N | ¬ Disc I.geom N A0 p.1.1} := measurable_fst hD
  have hZk0 : Zk N I.ε A0 A M I.geom Zr hk 0 =
      (fun u : UH N => fun i : Fin k => u.1 (Fin.castLE hk i)) ∘ (fun p : Samp (UH N) N => p.1) := by
    funext p i
    simp [Zk, stopT, hZ.start]
  have hpt : ∀ p : Samp (UH N) N,
      ENNReal.ofReal (if ((0 : ℝ≥0) : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
        Real.exp (-Aint N I.ε A0 A M Cs I.geom Zr 0 p) else 0) ≤
      {p : Samp (UH N) N | ¬ Disc I.geom N A0 p.1.1}.indicator 1 p := by
    intro p
    by_cases h : ((0 : ℝ≥0) : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p
    · have hnd := not_disc_of_zeta1_pos N I.ε A0 A M I.geom Zr p (by simpa using h)
      rw [hZ.start p] at hnd
      have hin : p ∈ {p : Samp (UH N) N | ¬ Disc I.geom N A0 p.1.1} := hnd
      have hA0 : Aint N I.ε A0 A M Cs I.geom Zr 0 p = 0 := by simp [Aint]
      rw [if_pos h, hA0, Set.indicator_of_mem hin]
      simp
    · rw [if_neg h]
      simp
  have hle : (Pr ν W).withDensity (fun p : Samp (UH N) N => ENNReal.ofReal (if ((0 : ℝ≥0) : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
        Real.exp (-Aint N I.ε A0 A M Cs I.geom Zr 0 p) else 0)) ≤
      (Pr ν W).restrict {p : Samp (UH N) N | ¬ Disc I.geom N A0 p.1.1} := by
    rw [← withDensity_indicator_one hS]
    exact withDensity_mono (Filter.Eventually.of_forall hpt)
  have hPF : (Pr ν W : Measure (Samp (UH N) N)).map (fun p => p.1) = ν := by
    unfold Pr
    simp
  unfold muK survMeasure
  rw [hZk0, ← Measure.map_map hG hF]
  refine le_trans (Measure.map_mono (Measure.map_mono hle hF) hG) (le_of_eq ?_)
  have key : Measure.map (fun p : Samp (UH N) N => p.1)
      ((Pr ν W : Measure (Samp (UH N) N)).restrict {p : Samp (UH N) N | ¬ Disc I.geom N A0 p.1.1}) =
      ν.restrict {u : UH N | ¬ Disc I.geom N A0 u.1} := by
    have h1 := Measure.restrict_map (μ := (Pr ν W : Measure (Samp (UH N) N))) hF hD
    rw [hPF] at h1
    exact h1.symm
  rw [key, hν]
  rfl


/-- The uniform law on the unit ball is a probability measure. -/
theorem unifBall_isProbabilityMeasure : IsProbabilityMeasure unifBall := by
  constructor
  have h0 : volume (Metric.ball (0 : Pos) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : Pos) one_pos).ne'
  have htop : volume (Metric.ball (0 : Pos) 1) ≠ ⊤ := measure_ball_lt_top.ne
  unfold unifBall
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]

/-- **Frame centred at any label is relabelled to `nuH`.** Relabelling the particles by a
permutation `π` with `π 0 = i` turns the frame centred at `i` into the frame centred at `0`, whose
law is `nuH`. The marks `(Y, B_0)` are not moved. -/
theorem nuH_frame_relabel (I : Interaction) (N : ℕ) [NeZero N] (μ1 : Measure Phase)
    [IsProbabilityMeasure μ1] (ρ0 : ℝ) (i : Fin N) (π : Equiv.Perm (Fin N)) (hπ : π (i0 N) = i) :
    (nuHAt I N i (Measure.pi fun _ : Fin N => μ1) ρ0).map
        (fun u : UH N => ((fun j => u.1 (π j)), u.2)) =
      nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0 := by
  have hRout : Measurable (fun u : UH N => ((fun j => u.1 (π j)), u.2)) :=
    (measurable_pi_iff.2 fun j => (measurable_pi_apply (π j)).comp measurable_fst).prodMk
      measurable_snd
  have hRz : Measurable (fun q : Config N × (Pos × Pos) => ((fun j => q.1 (π j)), q.2)) :=
    (measurable_pi_iff.2 fun j => (measurable_pi_apply (π j)).comp measurable_fst).prodMk
      measurable_snd
  have hΦi : Measurable (fun q : Config N × (Pos × Pos) =>
      (thetaInitAt I N i q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) :=
    (measurable_thetaInitAt I N i).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  have hΦ0 : Measurable (fun q : Config N × (Pos × Pos) =>
      (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) :=
    (measurable_thetaInit I N).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  have hcomp : (fun u : UH N => ((fun j => u.1 (π j)), u.2)) ∘
      (fun q : Config N × (Pos × Pos) => (thetaInitAt I N i q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) =
      (fun q : Config N × (Pos × Pos) => (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) ∘
      (fun q : Config N × (Pos × Pos) => ((fun j => q.1 (π j)), q.2)) := by
    funext q
    simp only [Function.comp]
    rw [thetaInit_relabel I N π i hπ]
  haveI := unifBall_isProbabilityMeasure
  have hbase : Measure.map (fun q : Config N × (Pos × Pos) => ((fun j => q.1 (π j)), q.2))
      (((Measure.pi fun _ : Fin N => μ1).restrict {z : Config N | ∀ j, ‖(z j).1‖ ≤ ρ0}).prod
      (unifBall.prod unifBall)) =
      ((Measure.pi fun _ : Fin N => μ1).restrict {z : Config N | ∀ j, ‖(z j).1‖ ≤ ρ0}).prod
      (unifBall.prod unifBall) := by
    have hfun : (fun q : Config N × (Pos × Pos) => ((fun j => q.1 (π j)), q.2)) =
        Prod.map (fun z : Config N => fun j => z (π j)) id := rfl
    rw [hfun, ← Measure.map_prod_map _ _ (measurable_pi_iff.2 fun j => measurable_pi_apply (π j))
      measurable_id, Measure.map_id, restrict_perm_invariant μ1 ρ0 N π]
  unfold nuHAt nuH
  rw [Measure.map_map hRout hΦi, hcomp, ← Measure.map_map hΦ0 hRz, hbase]

/-- **Exchangeability of `nuH`.** Permutations fixing the first label leave `nuH` invariant. -/
theorem nuH_exchangeable (I : Interaction) (N : ℕ) [NeZero N] (μ1 : Measure Phase)
    [IsProbabilityMeasure μ1] (ρ0 : ℝ) (π : Equiv.Perm (Fin N))
    (hπ : ∀ i : Fin N, i.val = 0 → π i = i) :
    (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0).map
        (fun u : UH N => ((fun i => u.1 (π i)), u.2)) =
      nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0 := by
  have h := nuH_frame_relabel I N μ1 ρ0 (i0 N) π (hπ (i0 N) rfl)
  rw [← nuH_eq_nuHAt] at h
  exact h

end VPFPChaos.Hierarchy
