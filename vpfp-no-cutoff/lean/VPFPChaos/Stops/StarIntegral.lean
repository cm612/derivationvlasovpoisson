module

public import VPFPChaos.Stops.ExitTools

/-! # The star integral of the free weight (`freeW_star_integral`)

For `l+1` particles, the free weight is `ofReal(freeW) = massW · ∏_i qv(v_i)`, where the position
weight `massW` is `ω(x_0)` on the whole space and `∏_i ω(x_i)` on the torus (with the exponent
`-1/255` absorbed into `omegaWt`). The `l` "star" factors `φ(rd(x_0, x_{s+1}))` tie every particle
to the common particle `x_0`.

**Argument.** Peel off the last particle `x_l` (`MeasurableEquiv.piFinSuccAbove` at `Fin.last`).
Its factor is `φ(rd(x_0, x_l)) · tail(x_l) · qv(v_l)`, where `tail = 1` (whole) or `omegaWt`
(torus). Its integral is at most `C_L ∫φ(‖z‖) · ∫qv` uniformly in `x_0`: for the torus by
`torus_one_particle`, for the whole space by `whole_one_particle` and `1 ≤ C_L`. Fubini
(`lintegral_prod_symm`) then gives the recursion `I_{l+1} ≤ I_l · c` with
`c = (C_L ∫φ(‖z‖)) · ∫qv`, and the base case `I_0 = (∫ω)(∫qv)` is a one-particle integral.

Library: `measurable_rd_pair`, `torus_one_particle`, `whole_one_particle`, `one_le_latticeC`,
`volume_preserving_piFinSuccAbove`, `lintegral_prod_symm`, `lintegral_prod_mul`,
`lintegral_mul_const`, `lintegral_const_mul`, `measurePreserving_piUnique`, `Fin.prod_univ_castSucc`,
`ENNReal.ofReal_prod_of_nonneg`, `Real.exp_sum`, `Real.mul_rpow`. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

/-- The position weight of an `(l+1)`-tuple: `ω(x_0)` on the whole space, `∏_i ω(x_i)` on the torus
(both with the exponent `-1/255`, as `omegaWt`). -/
noncomputable def massW (G : Geometry) (l : ℕ) (w : Fin (l + 1) → Phase) : ℝ≥0∞ :=
  match G with
  | .whole => omegaWt (w 0).1
  | .torus => ∏ i, omegaWt (w i).1

/-- The tail factor of the last particle: `1` on the whole space, `omegaWt` on the torus. -/
noncomputable def tailF (G : Geometry) (x : Pos) : ℝ≥0∞ :=
  match G with
  | .whole => 1
  | .torus => omegaWt x

/-- The real power of a finite product of positive reals. -/
theorem rpow_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 < f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a).le
      (Finset.prod_nonneg fun i _ => (hf i).le), ih]

/-- The free weight factorises as `massW · ∏ qv(v_i)`. -/
theorem ofReal_freeW_eq (G : Geometry) (l0 : ℝ) (l : ℕ) (hk : 0 < l + 1) (w : Fin (l + 1) → Phase) :
    ENNReal.ofReal (freeW G l0 hk w) = massW G l w * ∏ i, qv l0 (w i).2 := by
  have hp : ∀ x : Pos, 0 < omegaW x := fun x => Real.exp_pos _
  have hA : ENNReal.ofReal (omegaFac G hk w ^ (-(1 / 255 : ℝ))) = massW G l w := by
    cases G with
    | whole =>
      unfold omegaFac massW
      rw [if_pos rfl]
      rfl
    | torus =>
      unfold omegaFac massW
      rw [if_neg (by decide), rpow_prod_pos _ _ (fun i => hp _), ENNReal.ofReal_prod_of_nonneg
        (fun i _ => Real.rpow_nonneg (hp _).le _)]
      rfl
  have hB : ENNReal.ofReal (Real.exp (-(l0 / 2) * ∑ i, ‖(w i).2‖ ^ 2 / 255)) = ∏ i, qv l0 (w i).2 := by
    have hs : -(l0 / 2) * ∑ i, ‖(w i).2‖ ^ 2 / 255 = ∑ i, -(l0 / 510) * ‖(w i).2‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    rfl
  have ha : 0 ≤ omegaFac G hk w ^ (-(1 / 255 : ℝ)) :=
    Real.rpow_nonneg (by unfold omegaFac; split_ifs <;> [exact (hp _).le; exact Finset.prod_nonneg fun i _ => (hp _).le]) _
  unfold freeW
  rw [ENNReal.ofReal_mul ha, hA, hB]

/-- Splitting off the last particle in the mass. -/
theorem massW_succ (G : Geometry) (l : ℕ) (w : Fin (l + 1 + 1) → Phase) :
    massW G (l + 1) w = massW G l (Fin.init w) * tailF G (w (Fin.last (l + 1))).1 := by
  cases G with
  | whole =>
    simp only [massW, tailF, mul_one]
    rfl
  | torus =>
    simp only [massW, tailF]
    rw [Fin.prod_univ_castSucc]
    rfl

/-- Splitting off the last velocity factor. -/
theorem qv_prod_succ (l0 : ℝ) (l : ℕ) (w : Fin (l + 1 + 1) → Phase) :
    ∏ i, qv l0 (w i).2 = (∏ i : Fin (l + 1), qv l0 (Fin.init w i).2) * qv l0 (w (Fin.last (l + 1))).2 :=
  Fin.prod_univ_castSucc _

/-- Measurability of the position weight. -/
theorem measurable_massW (G : Geometry) (l : ℕ) : Measurable (massW G l) := by
  cases G with
  | whole =>
    exact measurable_omegaWt.comp ((measurable_fst).comp (measurable_pi_apply 0))
  | torus =>
    exact Finset.measurable_prod _ fun i _ =>
      measurable_omegaWt.comp (measurable_fst.comp (measurable_pi_apply i))

/-- Measurability of the tail factor. -/
theorem measurable_tailF (G : Geometry) : Measurable (tailF G) := by
  cases G with
  | whole => exact measurable_const
  | torus => exact measurable_omegaWt

/-- Measurability of the free weight (as `ℝ≥0∞`). -/
theorem measurable_ofReal_freeW (G : Geometry) (l0 : ℝ) (l : ℕ) (hk : 0 < l + 1) :
    Measurable (fun w : Fin (l + 1) → Phase => ENNReal.ofReal (freeW G l0 hk w)) := by
  have : (fun w : Fin (l + 1) → Phase => ENNReal.ofReal (freeW G l0 hk w)) =
      fun w => massW G l w * ∏ i, qv l0 (w i).2 := funext fun w => ofReal_freeW_eq G l0 l hk w
  rw [this]
  exact (measurable_massW G l).mul (Finset.measurable_prod _ fun i _ =>
    (measurable_qv l0).comp (measurable_snd.comp (measurable_pi_apply i)))

/-- The lattice constant `C_L` of the star bound. -/
noncomputable def latticeC : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 / 255)) * ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))

/-- The star integrand: the `l` star factors `φ(rd(x_0, x_{s+1}))` times the free weight of the
`(l+1)`-tuple. -/
noncomputable def starPart (G : Geometry) (l0 : ℝ) (φ : ℝ → ℝ≥0∞) (l : ℕ) (w : Fin (l + 1) → Phase) :
    ℝ≥0∞ :=
  (∏ s : Fin l, φ (rd G (w 0).1 (w s.succ).1)) * ENNReal.ofReal (freeW G l0 (Nat.succ_pos l) w)

/-- Measurability of a relative distance between two coordinates of a tuple. -/
theorem measurable_rdW (G : Geometry) {k : ℕ} (i j : Fin k) :
    Measurable (fun w : Fin k → Phase => rd G (w i).1 (w j).1) := by
  have h1 : Measurable (fun w : Fin k → Phase => ((w i).1, (w j).1)) :=
    (measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_fst.comp (measurable_pi_apply j))
  have h := (measurable_rd_pair G).comp h1
  exact h

/-- Measurability of the star integrand. -/
theorem measurable_starPart (G : Geometry) (l0 : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (l : ℕ) :
    Measurable (starPart G l0 φ l) :=
  (Finset.measurable_prod _ fun s _ => hφ.comp (measurable_rdW G 0 s.succ)).mul
    (measurable_ofReal_freeW G l0 l (Nat.succ_pos l))

/-- **Last particle.** Uniformly in `x_0`, the integral of the last particle's factor
`φ(rd(x_0, x)) · tail(x) · qv(v)` is at most `C_L ∫φ(‖z‖) · ∫qv`. Torus: `torus_one_particle`;
whole space: `whole_one_particle` and `1 ≤ C_L`. -/
theorem last_particle_bound (G : Geometry) (l0 : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (x0 : Pos) :
    ∫⁻ p : Pos × Pos, φ (rd G x0 p.1) * (tailF G p.1 * qv l0 p.2) ≤
      (latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u := by
  have hx : Measurable (fun x : Pos => φ (rd G x0 x) * tailF G x) :=
    (hφ.comp ((measurable_rd_pair G).comp (measurable_const.prodMk measurable_id))).mul
      (measurable_tailF G)
  have hv : Measurable (qv l0) := measurable_qv l0
  have hsplit : ∫⁻ p : Pos × Pos, φ (rd G x0 p.1) * (tailF G p.1 * qv l0 p.2) =
      (∫⁻ x : Pos, φ (rd G x0 x) * tailF G x) * ∫⁻ u : Pos, qv l0 u := by
    rw [Measure.volume_eq_prod]
    have h := lintegral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
      (f := fun x => φ (rd G x0 x) * tailF G x) (g := qv l0) hx.aemeasurable hv.aemeasurable
    simpa only [mul_assoc] using h
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  cases G with
  | whole =>
    simp only [tailF, mul_one]
    rw [whole_one_particle x0]
    exact le_mul_of_one_le_left zero_le one_le_latticeC
  | torus =>
    simp only [tailF]
    exact torus_one_particle x0 hφ

/-- **Base case.** For one particle, the star integral is `(∫ω)(∫qv)` exactly. -/
theorem starPart_zero_integral (G : Geometry) (l0 : ℝ) {φ : ℝ → ℝ≥0∞} :
    ∫⁻ w : Fin 1 → Phase, starPart G l0 φ 0 w =
      (∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u := by
  have h1 : ∀ w : Fin 1 → Phase, starPart G l0 φ 0 w = omegaWt (w 0).1 * qv l0 (w 0).2 := by
    intro w
    unfold starPart
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [ofReal_freeW_eq]
    cases G <;> simp [massW]
  have hmeas : Measurable (fun p : Pos × Pos => omegaWt p.1 * qv l0 p.2) :=
    (measurable_omegaWt.comp measurable_fst).mul ((measurable_qv l0).comp measurable_snd)
  calc ∫⁻ w : Fin 1 → Phase, starPart G l0 φ 0 w
      = ∫⁻ w : Fin 1 → Phase, (fun p : Pos × Pos => omegaWt p.1 * qv l0 p.2) (w 0) :=
        lintegral_congr fun w => h1 w
    _ = ∫⁻ p : Pos × Pos, omegaWt p.1 * qv l0 p.2 :=
        (measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure Phase))).lintegral_comp hmeas
    _ = (∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul measurable_omegaWt.aemeasurable (measurable_qv l0).aemeasurable

/-- Splitting of the star integrand: the last particle contributes its own star factor, and the
rest is the star integrand of the first `l+1` particles. -/
theorem starPart_succ_pt (G : Geometry) (l0 : ℝ) (φ : ℝ → ℝ≥0∞) (l : ℕ) (w : Fin (l + 1 + 1) → Phase) :
    starPart G l0 φ (l + 1) w = starPart G l0 φ l (Fin.init w) *
      (φ (rd G (w 0).1 (w (Fin.last (l + 1))).1) *
        (tailF G (w (Fin.last (l + 1))).1 * qv l0 (w (Fin.last (l + 1))).2)) := by
  have hprod : (∏ s : Fin (l + 1), φ (rd G (w 0).1 (w s.succ).1)) =
      (∏ s : Fin l, φ (rd G ((Fin.init w) 0).1 ((Fin.init w) s.succ).1)) *
        φ (rd G (w 0).1 (w (Fin.last (l + 1))).1) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.init, Fin.castSucc_zero]
  have hfree : ENNReal.ofReal (freeW G l0 (Nat.succ_pos (l + 1)) w) =
      ENNReal.ofReal (freeW G l0 (Nat.succ_pos l) (Fin.init w)) *
        (tailF G (w (Fin.last (l + 1))).1 * qv l0 (w (Fin.last (l + 1))).2) := by
    rw [ofReal_freeW_eq, ofReal_freeW_eq, massW_succ, qv_prod_succ]
    ring
  unfold starPart
  rw [hprod, hfree]
  ring

/-- The inverse of the last-particle splitting: the first `l+1` coordinates and the last one. -/
theorem piSplit_symm_apply (l : ℕ) (q : Phase × (Fin (l + 1) → Phase)) :
    Fin.init ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1 + 1) => Phase)
      (Fin.last (l + 1))).symm q) = q.2 ∧
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1 + 1) => Phase)
      (Fin.last (l + 1))).symm q) (Fin.last (l + 1)) = q.1 := by
  constructor
  · funext j
    simp [Fin.init, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same]

/-- **Star step.** Peeling the last particle, `I_{l+1} ≤ I_l · c` with
`c = (C_L ∫φ(‖z‖)) · ∫qv`. -/
theorem starPart_step (G : Geometry) (l0 : ℝ) (hl0 : 0 < l0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (l : ℕ) :
    ∫⁻ w : Fin (l + 1 + 1) → Phase, starPart G l0 φ (l + 1) w ≤
      (∫⁻ r : Fin (l + 1) → Phase, starPart G l0 φ l r) *
        ((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1 + 1) => Phase) (Fin.last (l + 1)) with he
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (l + 1 + 1) => Phase) (Fin.last (l + 1))
  have hmpS := MeasurePreserving.symm e hmp
  have hfun : ∀ w : Fin (l + 1 + 1) → Phase, starPart G l0 φ (l + 1) w =
      starPart G l0 φ l (Fin.init w) * (φ (rd G (w 0).1 (w (Fin.last (l + 1))).1) *
        (tailF G (w (Fin.last (l + 1))).1 * qv l0 (w (Fin.last (l + 1))).2)) :=
    starPart_succ_pt G l0 φ l
  rw [lintegral_congr hfun,
    ← hmpS.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding e.symm) _]
  -- the integrand in the split coordinates
  have hK : ∀ q : Phase × (Fin (l + 1) → Phase),
      starPart G l0 φ l (Fin.init (e.symm q)) * (φ (rd G ((e.symm q) 0).1 ((e.symm q) (Fin.last (l + 1))).1) *
        (tailF G ((e.symm q) (Fin.last (l + 1))).1 * qv l0 ((e.symm q) (Fin.last (l + 1))).2)) =
      starPart G l0 φ l q.2 * (φ (rd G (q.2 0).1 q.1.1) * (tailF G q.1.1 * qv l0 q.1.2)) := by
    intro q
    obtain ⟨h1, h2⟩ := piSplit_symm_apply l q
    have h0 : (e.symm q) 0 = q.2 0 := by
      have := congrFun h1 0
      simpa only [Fin.init, Fin.castSucc_zero] using this
    rw [h1, h0, h2]
  rw [lintegral_congr hK]
  have hsm : Measurable fun q : Phase × (Fin (l + 1) → Phase) =>
      starPart G l0 φ l q.2 * (φ (rd G (q.2 0).1 q.1.1) * (tailF G q.1.1 * qv l0 q.1.2)) := by
    have hs : Measurable fun q : Phase × (Fin (l + 1) → Phase) => starPart G l0 φ l q.2 :=
      (measurable_starPart G l0 hφ l).comp measurable_snd
    have hrd : Measurable fun q : Phase × (Fin (l + 1) → Phase) => rd G (q.2 0).1 q.1.1 := by
      have h1 : Measurable fun q : Phase × (Fin (l + 1) → Phase) => ((q.2 0).1, q.1.1) :=
        (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)).prodMk
          (measurable_fst.comp measurable_fst)
      have h := (measurable_rd_pair G).comp h1
      exact h
    have hr : Measurable fun q : Phase × (Fin (l + 1) → Phase) => φ (rd G (q.2 0).1 q.1.1) :=
      hφ.comp hrd
    have ht : Measurable fun q : Phase × (Fin (l + 1) → Phase) => tailF G q.1.1 :=
      (measurable_tailF G).comp (measurable_fst.comp measurable_fst)
    have hv : Measurable fun q : Phase × (Fin (l + 1) → Phase) => qv l0 q.1.2 :=
      (measurable_qv l0).comp (measurable_snd.comp measurable_fst)
    exact hs.mul (hr.mul (ht.mul hv))
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hsm.aemeasurable]
  rw [← lintegral_mul_const _ (measurable_starPart G l0 hφ l)]
  refine lintegral_mono fun r => ?_
  have hfm : Measurable fun p : Phase => φ (rd G (r 0).1 p.1) * (tailF G p.1 * qv l0 p.2) := by
    have h1 : Measurable fun p : Phase => ((r 0).1, p.1) :=
      measurable_const.prodMk measurable_fst
    have hrd0 := (measurable_rd_pair G).comp h1
    have hrd : Measurable fun p : Phase => rd G (r 0).1 p.1 := hrd0
    exact (hφ.comp hrd).mul ((measurable_tailF G).comp measurable_fst |>.mul
      ((measurable_qv l0).comp measurable_snd))
  simp only
  rw [lintegral_const_mul _ hfm]
  exact mul_le_mul_of_nonneg_left (last_particle_bound G l0 hφ (r 0).1) zero_le

/-- **Free weight star integral (`freeW_star_integral`).** For `l` star factors tied to a common
particle `x_0`, the integral is at most `(∫ω)(∫qv) · ((C_L ∫φ(‖z‖))·∫qv)^l`. -/
theorem freeW_star_integral (G : Geometry) (l0 : ℝ) (hl0 : 0 < l0) (l : ℕ) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ w : Fin (l + 1) → Phase,
        (∏ s : Fin l, φ (rd G (w 0).1 (w s.succ).1)) * ENNReal.ofReal (freeW G l0 (Nat.succ_pos l) w) ≤
      ((∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u) *
        ((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u) ^ l := by
  induction l with
  | zero =>
    rw [pow_zero, mul_one]
    exact (starPart_zero_integral G l0 (φ := φ)).le
  | succ l ih =>
    refine (starPart_step G l0 hl0 hφ l).trans ?_
    rw [pow_succ]
    have ih' : (∫⁻ r : Fin (l + 1) → Phase, starPart G l0 φ l r) ≤
        ((∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u) *
          ((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u) ^ l := ih
    calc (∫⁻ r : Fin (l + 1) → Phase, starPart G l0 φ l r) *
          ((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u)
        ≤ (((∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u) *
            ((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u) ^ l) *
          ((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u) :=
        mul_le_mul_of_nonneg_right ih' zero_le
      _ = ((∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u) *
          (((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u) ^ l *
            ((latticeC * ∫⁻ z : Pos, φ ‖z‖) * ∫⁻ u : Pos, qv l0 u)) := by ring

end VPFPChaos.Stops

end
