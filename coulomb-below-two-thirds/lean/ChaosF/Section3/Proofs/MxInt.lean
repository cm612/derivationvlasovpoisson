module

public import ChaosF.Section3.Proofs.MxIntA

/-! # Part F, Section 3: integrability of the three quantities `𝒬_s`, `𝒬_e`, `𝒬_a` (FILE MxInt, prefix `mxi_`, theorem `mxd_int`)

For a fixed source `j` the integrands are finite sums over the particles present at time `u`, of the summands
`qs`, `qe`, `qa` of `mx_Par`. Each summand is `if entry ≤ u then G u * (indicator) else 0` where `G` is built
from the continuous paths `u ↦ (γ u i, X_j u, V_j u)` on `[0, tf]` and the continuous speed functions; it is
interval integrable by `mxi_t1` / `mxi_t2` (MxIntA). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma mxi_bar1_c (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (j : Fin N) :
    ContinuousOn (fun u => (D.bar u j).1) (Icc 0 D.tf) :=
  fun u hu => (mx_bar_hasDeriv D hD hpad j hu).continuousAt.continuousWithinAt

lemma mxi_bar2_c (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (j : Fin N) :
    ContinuousOn (fun u => (D.bar u j).2) (Icc 0 D.tf) :=
  fun u hu => (mx_bar_snd_hasDeriv D hD hpad j hu).continuousAt.continuousWithinAt

lemma mxi_g1_c (D : Block N) (hD : D.Physical T pad f) (i : Fin N) :
    ContinuousOn (fun u => (D.γ u i).1) (Icc 0 D.tf) :=
  fun u hu => (hD.system.position i (Finset.mem_univ _) u hu).continuousWithinAt

lemma mxi_g2_c (D : Block N) (hD : D.Physical T pad f) (i : Fin N) :
    ContinuousOn (fun u => (D.γ u i).2) (Icc 0 D.tf) :=
  fun u hu => (hD.system.velocity i (Finset.mem_univ _) u hu).continuousWithinAt

/-- The continued path as a function of its argument, continuous on `[0, tf]`. -/
lemma mxi_Xgen (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ D.tf) (j : Fin N) : ContinuousOn (fun w => mx_X D s j w) (Icc 0 D.tf) := by
  have hbar1 := mxi_bar1_c D hD hpad j
  have hg1 := mxi_g1_c D hD j
  have hmin : ∀ w ∈ Icc 0 D.tf, min w s ∈ Icc 0 D.tf := fun w hw =>
    ⟨le_min hw.1 hs0, (min_le_right _ _).trans hs⟩
  have hmc : ContinuousOn (fun w => min w s) (Icc 0 D.tf) :=
    (continuous_id.min continuous_const).continuousOn
  unfold mx_X
  exact hbar1.add ((hg1.comp hmc hmin).sub (hbar1.comp hmc hmin))

/-- The source path `X_j(u)` of `mx_Par`, continuous on `[0, tf]`. -/
lemma mxi_Xc (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ D.tf) (j : Fin N) : ContinuousOn (fun u => mx_X D s j (max u 0)) (Icc 0 D.tf) :=
  (mxi_Xgen D hD hpad s hs0 hs j).comp (continuous_id.max continuous_const).continuousOn
    (fun u hu => ⟨le_max_right _ _, max_le hu.2 hD.range.1⟩)

/-- The reference velocity at `max u 0`, continuous on `[0, tf]`. -/
lemma mxi_Vc (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (j : Fin N) :
    ContinuousOn (fun u => (D.bar (max u 0) j).2) (Icc 0 D.tf) :=
  (mxi_bar2_c D hD hpad j).comp (continuous_id.max continuous_const).continuousOn
    (fun u hu => ⟨le_max_right _ _, max_le hu.2 hD.range.1⟩)

/-- The integrability of the three summands for one source `j`. -/
theorem mxd_int (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) :
    mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR := by
  unfold mxd_IntStmt mxd_Forall
  intro CE C₀ _ _ M _
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 0 < pad → 2 * sc eH N < pad := by
    by_cases h : 0 < pad
    · obtain ⟨N₀, hN₀⟩ := mk_pad pad h
      exact ⟨N₀, fun N hN hN2 _ => hN₀ N hN hN2⟩
    · exact ⟨0, fun _ _ _ hp => absurd hp h⟩
  refine ⟨1, 1, one_pos, one_pos, 0, N₀, ?_⟩
  intro f N hN hN2 x hx
  intro j hj
  have hpos : 0 < pad := hx.ready.data.pad_pos
  have hpad2 : 2 * sc eH N < pad := hN₀ N hN hN2 hpos
  have hD := hx.ready.physical
  have hpad : x.D.tf < pad := lt_of_le_of_lt hD.range.2 hpad2
  have htf : x.t ≤ x.D.tf := hx.pref.1.2.2.1
  have ht0 : 0 ≤ x.t := hx.tpos.le
  have hSub : Icc 0 x.t ⊆ Icc 0 x.D.tf := Icc_subset_Icc le_rfl htf
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hWpos : 0 < sc eW N := mx_sc_pos _ N hNp
  have hWrpos : 0 < sc eWr N := mx_sc_pos _ N hNp
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  obtain ⟨hhp, hA0, hbp⟩ := mxi_hh_facts N hNp x.κ
  have hD0 : 0 ≤ x.D.tf := hD.range.1
  -- continuity on `[0, t]` of the atoms
  have hX : ∀ j, ContinuousOn (fun u => x.X j u) (Icc 0 x.t) := fun j =>
    (mxi_Xc x.D hD hpad (x.σ j) (hx.sig j).1 ((hx.sig j).2.trans htf) j).mono hSub
  have hV : ∀ j, ContinuousOn (fun u => x.V j u) (Icc 0 x.t) := fun j =>
    (mxi_Vc x.D hD hpad j).mono hSub
  have hg1 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).1) (Icc 0 x.t) := fun i =>
    (mxi_g1_c x.D hD i).mono hSub
  have hg2 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).2) (Icc 0 x.t) := fun i =>
    (mxi_g2_c x.D hD i).mono hSub
  have hxr : ∀ i j, ContinuousOn (fun u => x.xr u i j) (Icc 0 x.t) := fun i j => (hg1 i).sub (hX j)
  have hvr : ∀ i j, ContinuousOn (fun u => x.vr u i j) (Icc 0 x.t) := fun i j => (hg2 i).sub (hV j)
  have hGam : ∀ i j, ContinuousOn (fun u => x.Gam M (x.vr u i j)) (Icc 0 x.t) := fun i j =>
    (mxi_gam_cont _ _ M).comp_continuousOn (hvr i j)
  have hcW : ∀ i j, ContinuousOn (fun u => mx_c (sc eW N) (x.vr u i j)) (Icc 0 x.t) := fun i j =>
    (mxi_c_cont hWpos).comp_continuousOn (hvr i j)
  have hcWr : ∀ i j, ContinuousOn (fun u => mx_c (sc eWr N) (x.vr u i j)) (Icc 0 x.t) := fun i j =>
    (mxi_c_cont hWrpos).comp_continuousOn (hvr i j)
  have hpw : ∀ i j, ContinuousOn (fun u => x.pwv (x.vr u i j)) (Icc 0 x.t) := fun i j =>
    (mxi_pw_cont hhp hA0 hbp hWpos).comp_continuousOn (hvr i j)
  have hden : ∀ i j, ContinuousOn (fun u => x.D.ε + ‖x.xr u i j‖) (Icc 0 x.t) := fun i j =>
    continuousOn_const.add (hxr i j).norm
  have hden0 : ∀ i j, ∀ u ∈ Icc 0 x.t, x.D.ε + ‖x.xr u i j‖ ≠ 0 := fun i j u _ =>
    (add_pos_of_pos_of_nonneg hε (norm_nonneg _)).ne'
  have hpw0 : ∀ i j, ∀ u ∈ Icc 0 x.t, x.pwv (x.vr u i j) ≠ 0 := fun i j u _ =>
    (mx_pw_pos _ _ _ _ hhp hA0 hbp hWpos _).ne'
  have hvr2 : ∀ i j, ContinuousOn (fun u => ‖x.vr u i j‖ ^ 2) (Icc 0 x.t) := fun i j =>
    (hvr i j).norm.pow 2
  -- the three summands `G * indicator`
  have hGs : ∀ i j, ContinuousOn (fun u => x.s2 * x.Gam M (x.vr u i j) * ‖x.vr u i j‖ ^ 2 *
      mx_c (sc eW N) (x.vr u i j) / (x.D.ε + ‖x.xr u i j‖)) (Icc 0 x.t) := fun i j =>
    ((((continuousOn_const.mul (hGam i j)).mul (hvr2 i j)).mul (hcW i j)).div (hden i j)
      (fun u hu => hden0 i j u hu))
  have hGe : ∀ i j, ContinuousOn (fun u => x.s2 * x.F2 M (x.vr u i j) * ‖x.vr u i j‖ ^ 2 /
      (x.D.ε + ‖x.xr u i j‖)) (Icc 0 x.t) := fun i j => by
    have hF2 : ContinuousOn (fun u => x.F2 M (x.vr u i j)) (Icc 0 x.t) := by
      have hh2 : ContinuousOn (fun u => mx_h (‖x.vr u i j‖ ^ 2 / (sc eW N) ^ 2)) (Icc 0 x.t) :=
        mxi_h_cont.comp_continuousOn ((hvr2 i j).div_const _)
      exact ((hh2.mul (hGam i j)).mul ((hcWr i j).sub (hcW i j)))
    exact (((continuousOn_const.mul hF2).mul (hvr2 i j)).div (hden i j)
      (fun u hu => hden0 i j u hu))
  have hGa : ∀ i j, ContinuousOn (fun u => x.s2 * x.Gam M (x.vr u i j) / x.pwv (x.vr u i j))
      (Icc 0 x.t) := fun i j =>
    ((continuousOn_const.mul (hGam i j)).div (hpw i j) (fun u hu => hpw0 i j u hu))
  have hQs : ∀ i j, MeasurableSet ({u | ‖x.xr u i j‖ ≤ x.pwv (x.vr u i j)} ∩ Icc 0 x.t) :=
    fun i j => mxi_le (hxr i j).norm (hpw i j)
  have hQa : ∀ i j, MeasurableSet ({u | x.pwv (x.vr u i j) ≤ ‖x.xr u i j‖ ∧
      ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j)} ∩ Icc 0 x.t) := fun i j =>
    mxi_and (mxi_le (hpw i j) (hxr i j).norm) (mxi_le (hxr i j).norm (continuousOn_const.mul (hpw i j)))
  -- the sums over the present particles are sums over `A` with the entry indicator
  have key : ∀ q : ℝ → Fin N → Fin N → ℝ, (fun u => ∑ i ∈ x.B u, q u i j) =
      fun u => ∑ i ∈ x.A, (if x.H.entry x.D i ≤ u then q u i j else 0) := by
    intro q
    funext u
    unfold mx_Par.B Sparse.members
    rw [Finset.sum_filter]
  refine ⟨?_, ?_, ?_⟩
  · rw [key (fun u i j => x.qs M u i j)]
    have hterm : ∀ i ∈ x.A, IntervalIntegrable
        (fun u => if x.H.entry x.D i ≤ u then x.qs M u i j else 0) volume 0 x.t := fun i _ =>
      mxi_t1 (G := fun u => x.s2 * x.Gam M (x.vr u i j) * ‖x.vr u i j‖ ^ 2 *
        mx_c (sc eW N) (x.vr u i j) / (x.D.ε + ‖x.xr u i j‖))
        (Q := fun u => ‖x.xr u i j‖ ≤ x.pwv (x.vr u i j)) ht0 (hGs i j) (hQs i j)
    convert IntervalIntegrable.sum x.A hterm using 1
    funext u
    simp [Finset.sum_apply]
  · rw [key (fun u i j => x.qe M u i j)]
    have hterm : ∀ i ∈ x.A, IntervalIntegrable
        (fun u => if x.H.entry x.D i ≤ u then x.qe M u i j else 0) volume 0 x.t := fun i _ =>
      mxi_t2 (G := fun u => x.s2 * x.F2 M (x.vr u i j) * ‖x.vr u i j‖ ^ 2 /
        (x.D.ε + ‖x.xr u i j‖)) (Q := fun u => ‖x.xr u i j‖ ≤ x.pwv (x.vr u i j))
        (τ := x.tau j) ht0 (hGe i j) (hQs i j)
    convert IntervalIntegrable.sum x.A hterm using 1
    funext u
    simp [Finset.sum_apply]
  · rw [key (fun u i j => x.qa M u i j)]
    have hterm : ∀ i ∈ x.A, IntervalIntegrable
        (fun u => if x.H.entry x.D i ≤ u then x.qa M u i j else 0) volume 0 x.t := fun i _ =>
      mxi_t1 (e := x.H.entry x.D i) (G := fun u => x.s2 * x.Gam M (x.vr u i j) / x.pwv (x.vr u i j))
        (Q := fun u => x.pwv (x.vr u i j) ≤ ‖x.xr u i j‖ ∧ ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j))
        ht0 (hGa i j) (hQa i j)
    convert IntervalIntegrable.sum x.A hterm using 1
    funext u
    simp [Finset.sum_apply]

end ChaosF.Proofs
