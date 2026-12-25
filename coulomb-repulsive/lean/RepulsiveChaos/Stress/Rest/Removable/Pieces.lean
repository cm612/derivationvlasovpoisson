module
public import RepulsiveChaos.Stress.Rest.Removable.GatedDefs
public import RepulsiveChaos.Stress.Rest.Removable.Packed
public import RepulsiveChaos.Stress.Rest.Removable.RemovalGrad

/-!
# Part II of the R3 split (nominal form): linearity of the scalar, of its derivative and of the four pieces

RS8 `scalarK_subSum`, RS9 `scalarKDeriv_subSum`, RS10 `pieces_subSum`, RS12 `gated_pieces_integrable`.
Source: `harness/blueprint/lean/RemovableSplit.lean`, Part II.  The sums of bumps are finite sums, so the
additivity comes from `velHess_finset_sum`, `fderiv_lambda_sum`, `integral_finsetSum` and `inner_sum`.
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical

/-- The restriction of a `C³` function to the slice `v ↦ (t, (z₁, v))` is `C³`. -/
theorem slice_contDiff {f : ℝ × Phase → ℝ} (hf : ContDiff ℝ 3 f) (t : ℝ) (z1 : Pos) :
    ContDiff ℝ 3 (fun w : Pos => f (t, (z1, w))) :=
  hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- Application of a finite sum of continuous linear maps (any normed spaces). -/
theorem clm_sum_apply_gen {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq ι] (s : Finset ι) (L : ι → E →L[ℝ] F) (e : E) :
    (∑ i ∈ s, L i) e = ∑ i ∈ s, L i e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, ih]

set_option maxHeartbeats 400000 in
/-- `velGrad` of a finite sum of bumps is the sum of the `velGrad`s. -/
theorem velGrad_subSum_eq {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (t : ℝ) (z : Phase) :
    velGrad (subSum Tn c β S) t z = ∑ α ∈ S, velGrad (bumpIn Tn (c α) (β α)) t z := by
  obtain ⟨z1, z2⟩ := z
  unfold velGrad gradient
  have hdiff : ∀ α ∈ S, DifferentiableAt ℝ (fun w : Pos => bumpIn Tn (c α) (β α) (t, (z1, w))) z2 :=
    fun α _ => ((slice_contDiff (bumpIn_contDiff Tn (c α) (β α) (hβ α)) t z1).differentiable
      (by norm_num)) z2
  have hfun : (fun w : Pos => subSum Tn c β S (t, (z1, w))) =
      fun w => ∑ α ∈ S, bumpIn Tn (c α) (β α) (t, (z1, w)) := rfl
  show (InnerProductSpace.toDual ℝ Pos).symm
      (fderiv ℝ (fun w : Pos => subSum Tn c β S (t, (z1, w))) z2) = _
  rw [hfun, fderiv_lambda_sum S (fun α w => bumpIn Tn (c α) (β α) (t, (z1, w))) z2 hdiff, map_sum]

/-- The `x`-slice of `velGrad` of one bump is differentiable. -/
theorem diff_x_velGrad {h : ℝ × Phase → ℝ} (hh : ContDiff ℝ 3 h) (t : ℝ) (w x0 : Pos) :
    DifferentiableAt ℝ (fun x : Pos => velGrad h t (x, w)) x0 := by
  have hC2 : ContDiff ℝ 2 (fun z : ℝ × Phase => velGrad h z.1 z.2) := (velDerivs_contDiff hh).1
  have hcomp : ContDiff ℝ 2 (fun x : Pos => ((t, (x, w)) : ℝ × Phase)) := by fun_prop
  exact ((hC2.comp hcomp).differentiable (by norm_num)) x0

/-- `D_x` of the `velGrad` of a finite sum of bumps (fixed `w`). -/
theorem fderiv_x_velGrad_subSum {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (t : ℝ) (x0 w : Pos) :
    fderiv ℝ (fun x : Pos => velGrad (subSum Tn c β S) t (x, w)) x0 =
      ∑ α ∈ S, fderiv ℝ (fun x : Pos => velGrad (bumpIn Tn (c α) (β α)) t (x, w)) x0 := by
  have hfun : (fun x : Pos => velGrad (subSum Tn c β S) t (x, w)) =
      fun x => ∑ α ∈ S, velGrad (bumpIn Tn (c α) (β α)) t (x, w) :=
    funext fun x => velGrad_subSum_eq Tn c β hβ S t (x, w)
  rw [hfun]
  exact fderiv_fun_sum (fun α _ => diff_x_velGrad (bumpIn_contDiff Tn (c α) (β α) (hβ α)) t w x0)

/-- `velHess` of a finite sum of bumps is the sum of the `velHess`s. -/
theorem velHess_subSum_eq {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (t : ℝ) (z : Phase) :
    velHess (subSum Tn c β S) t z = ∑ α ∈ S, velHess (bumpIn Tn (c α) (β α)) t z := by
  obtain ⟨z1, z2⟩ := z
  exact velHess_finset_sum S (fun α => bumpIn Tn (c α) (β α)) t z1 z2
    (fun α => slice_contDiff (bumpIn_contDiff Tn (c α) (β α) (hβ α)) t z1)

/-- `D_{(t,z)}` of the `velHess` of a finite sum of bumps is the sum of the derivatives. -/
theorem fderiv_t_velHess_subSum {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (q : ℝ × Phase) :
    fderiv ℝ (fun y : ℝ × Phase => velHess (subSum Tn c β S) y.1 y.2) q =
      ∑ α ∈ S, fderiv ℝ (fun y : ℝ × Phase => velHess (bumpIn Tn (c α) (β α)) y.1 y.2) q := by
  have hfun : (fun y : ℝ × Phase => velHess (subSum Tn c β S) y.1 y.2) =
      fun y : ℝ × Phase => ∑ α ∈ S, velHess (bumpIn Tn (c α) (β α)) y.1 y.2 :=
    funext fun y => velHess_subSum_eq Tn c β hβ S y.1 y.2
  rw [hfun]
  exact fderiv_fun_sum (fun α _ => ((velDerivs_contDiff (bumpIn_contDiff Tn (c α) (β α) (hβ α))).2.differentiable
    (by norm_num)) q)

/-- The hessian pairing `hessNN` of a sum of bumps is the sum of the pairings. -/
theorem hessNN_subSum_eq {n m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (a : StressPaths n) (t : ℝ) (i j : Fin n) (u : ℝ) :
    hessNN (subSum Tn c β S) a t i j u = ∑ α ∈ S, hessNN (bumpIn Tn (c α) (β α)) a t i j u := by
  unfold hessNN
  rw [velHess_subSum_eq Tn c β hβ S t (chordPt a t i j u), clm_sum_apply_gen, inner_sum]

/-- The hessian pairing of one bump is continuous in `u`. -/
theorem hessNN_bump_integrable {n : ℕ} (a : StressPaths n) (h : ℝ × Phase → ℝ) (hh : ContDiff ℝ 3 h)
    (t : ℝ) (i j : Fin n) :
    IntegrableOn (fun u => hessNN h a t i j u) (Icc (0:ℝ) 1) := by
  have hH1 : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess h z.1 z.2) := (velDerivs_contDiff hh).2
  have hc : Continuous (fun u => hessNN h a t i j u) := by
    unfold hessNN
    exact continuous_const.inner (velHess_chordPt_continuous a hH1 t i j (relN a t i j))
  exact hc.integrableOn_Icc

/-- (RS8) `scalarK` is additive in `g` for sums of bumps. -/
theorem scalarK_subSum {n m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    scalarK (subSum Tn c β S) a t i j = ∑ α ∈ S, scalarK (bumpIn Tn (c α) (β α)) a t i j := by
  have hsum : (∫ u in Icc (0:ℝ) 1, hessNN (subSum Tn c β S) a t i j u) =
      ∑ α ∈ S, ∫ u in Icc (0:ℝ) 1, hessNN (bumpIn Tn (c α) (β α)) a t i j u := by
    rw [← integral_finsetSum S (fun α _ => hessNN_bump_integrable a _
      (bumpIn_contDiff Tn (c α) (β α) (hβ α)) t i j)]
    congr 1
    funext u
    exact hessNN_subSum_eq Tn c β hβ S a t i j u
  simp only [scalarK]
  rw [hsum, Finset.mul_sum]

/-- The integrand of the `t`-derivative of `scalarK` (the second integral of `scalarKDeriv`). -/
noncomputable def kdInt {n : ℕ} (p : StressParams) (g : ℝ × Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n)
    (u : ℝ) : ℝ :=
  inner ℝ (relN a t i j)
      (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, chordPt a t i j u)
        (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j))) (relN a t i j)) +
    2 * inner ℝ (velHess g t (chordPt a t i j u) (relN a t i j)) ((relR a t i j)⁻¹ • perpV a t i j)

/-- The integrand `kdInt` of one bump is integrable on `[0,1]`. -/
theorem kdInt_bump_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (h : ℝ × Phase → ℝ)
    (hh : ContDiff ℝ 3 h) (t : ℝ) (i j : Fin n) :
    IntegrableOn (fun u => kdInt p h a t i j u) (Icc (0:ℝ) 1) := by
  have hH1 : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess h z.1 z.2) := (velDerivs_contDiff hh).2
  have hFD : Continuous (fderiv ℝ (fun y : ℝ × Phase => velHess h y.1 y.2)) :=
    hH1.continuous_fderiv (by norm_num)
  have hc1 : Continuous (fun u : ℝ => fderiv ℝ (fun y : ℝ × Phase => velHess h y.1 y.2) (t, chordPt a t i j u)) :=
    hFD.comp (continuous_const.prodMk (chordPt_continuous_u a t i j))
  have hw : Continuous (fun u : ℝ => ((1 : ℝ), (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j))) : ℝ → ℝ × Phase) := by
    unfold chord
    fun_prop
  have hA : Continuous (fun u : ℝ => inner ℝ (relN a t i j)
      (fderiv ℝ (fun y : ℝ × Phase => velHess h y.1 y.2) (t, chordPt a t i j u)
        (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j))) (relN a t i j))) :=
    continuous_const.inner ((hc1.clm_apply hw).clm_apply continuous_const)
  have hB : Continuous (fun u : ℝ => inner ℝ (velHess h t (chordPt a t i j u) (relN a t i j))
      ((relR a t i j)⁻¹ • perpV a t i j)) :=
    (velHess_chordPt_continuous a hH1 t i j (relN a t i j)).inner continuous_const
  have hc : Continuous (fun u => kdInt p h a t i j u) := by
    unfold kdInt
    exact hA.add (continuous_const.mul hB)
  exact hc.integrableOn_Icc

/-- Splitting of a sum over the alive labels into indicators (the alive set at `t` is `{α | t < ρ α}`). -/
theorem sum_alive_indicator {m : ℕ} (ρ : Fin m → ℝ) (f : Fin m → ℝ → ℝ) (t : ℝ) :
    ∑ α ∈ aliveAt ρ t, f α t = ∑ α, (Iio (ρ α)).indicator (fun s => f α s) t := by
  unfold aliveAt
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : t < ρ α
  · simp [Set.indicator_apply, h]
  · simp [Set.indicator_apply, h]

/-- (RS9) `scalarKDeriv` is additive in `g` for sums of bumps. -/
theorem scalarKDeriv_subSum {n m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase)
    (β : Fin m → Phase → ℝ) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (a : StressPaths n)
    (t : ℝ) (i j : Fin n) :
    scalarKDeriv p (subSum Tn c β S) a t i j = ∑ α ∈ S, scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j := by
  have hsum1 : (∫ u in Icc (0:ℝ) 1, hessNN (subSum Tn c β S) a t i j u) =
      ∑ α ∈ S, ∫ u in Icc (0:ℝ) 1, hessNN (bumpIn Tn (c α) (β α)) a t i j u := by
    rw [← integral_finsetSum S (fun α _ => hessNN_bump_integrable a _
      (bumpIn_contDiff Tn (c α) (β α) (hβ α)) t i j)]
    congr 1
    funext u
    exact hessNN_subSum_eq Tn c β hβ S a t i j u
  have hsum2 : (∫ u in Icc (0:ℝ) 1, kdInt p (subSum Tn c β S) a t i j u) =
      ∑ α ∈ S, ∫ u in Icc (0:ℝ) 1, kdInt p (bumpIn Tn (c α) (β α)) a t i j u := by
    rw [← integral_finsetSum S (fun α _ => kdInt_bump_integrable p a _
      (bumpIn_contDiff Tn (c α) (β α) (hβ α)) t i j)]
    congr 1
    funext u
    unfold kdInt
    rw [fderiv_t_velHess_subSum Tn c β hβ S (t, chordPt a t i j u),
      velHess_subSum_eq Tn c β hβ S t (chordPt a t i j u)]
    simp only [clm_sum_apply_gen, inner_sum, sum_inner, Finset.mul_sum, Finset.sum_add_distrib]
  have hK : ∀ g : ℝ × Phase → ℝ, scalarKDeriv p g a t i j =
      fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i - dimAccel p a t j) *
        (∫ u in Icc (0:ℝ) 1, hessNN g a t i j u) +
      stressPsi (relV a t i j) * ∫ u in Icc (0:ℝ) 1, kdInt p g a t i j u := fun g => rfl
  simp only [hK, hsum1, hsum2, Finset.mul_sum, Finset.sum_add_distrib]

/-- (RS10) The four pieces are additive in `g`, for sums of bumps. -/
theorem pieces_subSum {n m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase)
    (β : Fin m → Phase → ℝ) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (a : StressPaths n)
    (t : ℝ) (i j : Fin n) :
    pieceA p a (subSum Tn c β S) t i j = ∑ α ∈ S, pieceA p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceK p a (subSum Tn c β S) t i j = ∑ α ∈ S, pieceK p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceC p a (subSum Tn c β S) t i j = ∑ α ∈ S, pieceC p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceD p a (subSum Tn c β S) t i j = ∑ α ∈ S, pieceD p a (bumpIn Tn (c α) (β α)) t i j := by
  have hG : ∀ α, ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad (bumpIn Tn (c α) (β α)) z.1 z.2) :=
    fun α => (velDerivs_contDiff (bumpIn_contDiff Tn (c α) (β α) (hβ α))).1.of_le (by norm_num)
  have hH : ∀ α, ContDiff ℝ 1 (fun z : ℝ × Phase => velHess (bumpIn Tn (c α) (β α)) z.1 z.2) :=
    fun α => (velDerivs_contDiff (bumpIn_contDiff Tn (c α) (β α) (hβ α))).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hI : (∫ u in Icc (0:ℝ) 1, fderiv ℝ (fun x : Pos => velGrad (subSum Tn c β S) t
        (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j)) (relX a t i j)) =
        ∑ α ∈ S, ∫ u in Icc (0:ℝ) 1, fderiv ℝ (fun x : Pos => velGrad (bumpIn Tn (c α) (β α)) t
          (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j)) (relX a t i j) := by
      rw [← integral_finsetSum S (fun α _ => (spatial_u_continuous a (hG α) t i j).integrableOn_Icc)]
      congr 1
      funext u
      rw [fderiv_x_velGrad_subSum Tn c β hβ S t (chord u (a.x t i) (a.x t j)) (chord u (a.v t i) (a.v t j)),
        clm_sum_apply_gen]
    unfold pieceA
    rw [hI, inner_sum, Finset.mul_sum]
  · unfold pieceK
    rw [scalarK_subSum Tn c β hβ S a t i j, Finset.mul_sum]
  · have hI : (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j)
        (velHess (subSum Tn c β S) t (chordPt a t i j u) (perpV a t i j))) =
        ∑ α ∈ S, ∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j)
          (velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u) (perpV a t i j)) := by
      rw [← integral_finsetSum S (fun α _ => (continuous_const.inner
        (velHess_chordPt_continuous a (hH α) t i j (perpV a t i j))).integrableOn_Icc)]
      congr 1
      funext u
      rw [velHess_subSum_eq Tn c β hβ S t (chordPt a t i j u), clm_sum_apply_gen, inner_sum]
    unfold pieceC
    rw [hI, Finset.mul_sum]
  · have hI : (∫ u in Icc (0:ℝ) 1, velHess (subSum Tn c β S) t (chordPt a t i j u) (relV a t i j)) =
        ∑ α ∈ S, ∫ u in Icc (0:ℝ) 1, velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u) (relV a t i j) := by
      rw [← integral_finsetSum S (fun α _ => (velHess_chordPt_continuous a (hH α) t i j
        (relV a t i j)).integrableOn_Icc)]
      congr 1
      funext u
      rw [velHess_subSum_eq Tn c β hβ S t (chordPt a t i j u), clm_sum_apply_gen]
    unfold pieceD
    rw [hI, inner_sum, Finset.mul_sum]

/-- Singleton sums: the piece of `subSum {α}` is the piece of the bump `α`. -/
theorem pieces_single {n m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (a : StressPaths n) (α : Fin m) (t : ℝ) (i j : Fin n) :
    pieceA p a (subSum Tn c β {α}) t i j = pieceA p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceK p a (subSum Tn c β {α}) t i j = pieceK p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceC p a (subSum Tn c β {α}) t i j = pieceC p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceD p a (subSum Tn c β {α}) t i j = pieceD p a (bumpIn Tn (c α) (β α)) t i j := by
  obtain ⟨h1, h2, h3, h4⟩ := pieces_subSum p Tn c β hβ {α} a t i j
  simp only [Finset.sum_singleton] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- (RS12) Pair-level integrability of the four pieces of the gated sum. -/
theorem gated_pieces_integrable {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => pieceA p a (gatedSum Tn c ρ β) t i j) (Icc 0 p.T) ∧
    IntegrableOn (fun t => pieceK p a (gatedSum Tn c ρ β) t i j) (Icc 0 p.T) ∧
    IntegrableOn (fun t => pieceC p a (gatedSum Tn c ρ β) t i j) (Icc 0 p.T) ∧
    IntegrableOn (fun t => pieceD p a (gatedSum Tn c ρ β) t i j) (Icc 0 p.T) := by
  have hβ := hP.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hint : ∀ α, IntegrableOn (fun s => pieceA p a (bumpIn Tn (c α) (β α)) s i j) (Icc 0 p.T) := by
      intro α
      have hc : ContinuousOn (fun s => pieceA p a (subSum Tn c β {α}) s i j) (Icc 0 p.T) :=
        pair_spatial_continuousOn a ha (hP.2.1 {α}).2.1 hij
      exact (hc.integrableOn_compact isCompact_Icc).congr_fun
        (fun s _ => (pieces_single p Tn c β hβ a α s i j).1) measurableSet_Icc
    have eq : (fun t => pieceA p a (gatedSum Tn c ρ β) t i j) =
        fun t => ∑ α, (Iio (ρ α)).indicator (fun s => pieceA p a (bumpIn Tn (c α) (β α)) s i j) t := by
      funext t
      rw [(pieces_gated p a Tn c ρ β t i j).1, (pieces_subSum p Tn c β hβ (aliveAt ρ t) a t i j).1,
        sum_alive_indicator ρ (fun α s => pieceA p a (bumpIn Tn (c α) (β α)) s i j) t]
    rw [eq]
    exact integrable_finsetSum _ (fun α _ => (hint α).indicator measurableSet_Iio)
  · have hint : ∀ α, IntegrableOn (fun s => pieceK p a (bumpIn Tn (c α) (β α)) s i j) (Icc 0 p.T) := by
      intro α
      have hc : ContinuousOn (fun s => pieceK p a (subSum Tn c β {α}) s i j) (Icc 0 p.T) :=
        XK_continuousOn a ha (hP.2.1 {α}) hij
      exact (hc.integrableOn_compact isCompact_Icc).congr_fun
        (fun s _ => (pieces_single p Tn c β hβ a α s i j).2.1) measurableSet_Icc
    have eq : (fun t => pieceK p a (gatedSum Tn c ρ β) t i j) =
        fun t => ∑ α, (Iio (ρ α)).indicator (fun s => pieceK p a (bumpIn Tn (c α) (β α)) s i j) t := by
      funext t
      rw [(pieces_gated p a Tn c ρ β t i j).2.1, (pieces_subSum p Tn c β hβ (aliveAt ρ t) a t i j).2.1,
        sum_alive_indicator ρ (fun α s => pieceK p a (bumpIn Tn (c α) (β α)) s i j) t]
    rw [eq]
    exact integrable_finsetSum _ (fun α _ => (hint α).indicator measurableSet_Iio)
  · have hint : ∀ α, IntegrableOn (fun s => pieceC p a (bumpIn Tn (c α) (β α)) s i j) (Icc 0 p.T) := by
      intro α
      have hc : ContinuousOn (fun s => pieceC p a (subSum Tn c β {α}) s i j) (Icc 0 p.T) :=
        XC_continuousOn a ha (hP.2.1 {α}).2.2.1 hij
      exact (hc.integrableOn_compact isCompact_Icc).congr_fun
        (fun s _ => (pieces_single p Tn c β hβ a α s i j).2.2.1) measurableSet_Icc
    have eq : (fun t => pieceC p a (gatedSum Tn c ρ β) t i j) =
        fun t => ∑ α, (Iio (ρ α)).indicator (fun s => pieceC p a (bumpIn Tn (c α) (β α)) s i j) t := by
      funext t
      rw [(pieces_gated p a Tn c ρ β t i j).2.2.1, (pieces_subSum p Tn c β hβ (aliveAt ρ t) a t i j).2.2.1,
        sum_alive_indicator ρ (fun α s => pieceC p a (bumpIn Tn (c α) (β α)) s i j) t]
    rw [eq]
    exact integrable_finsetSum _ (fun α _ => (hint α).indicator measurableSet_Iio)
  · have hint : ∀ α, IntegrableOn (fun s => pieceD p a (bumpIn Tn (c α) (β α)) s i j) (Icc 0 p.T) := by
      intro α
      have hc : ContinuousOn (fun s => pieceD p a (subSum Tn c β {α}) s i j) (Icc 0 p.T) :=
        XD_continuousOn a ha (hP.2.1 {α}).2.2.1 hij
      exact (hc.integrableOn_compact isCompact_Icc).congr_fun
        (fun s _ => (pieces_single p Tn c β hβ a α s i j).2.2.2) measurableSet_Icc
    have eq : (fun t => pieceD p a (gatedSum Tn c ρ β) t i j) =
        fun t => ∑ α, (Iio (ρ α)).indicator (fun s => pieceD p a (bumpIn Tn (c α) (β α)) s i j) t := by
      funext t
      rw [(pieces_gated p a Tn c ρ β t i j).2.2.2, (pieces_subSum p Tn c β hβ (aliveAt ρ t) a t i j).2.2.2,
        sum_alive_indicator ρ (fun α s => pieceD p a (bumpIn Tn (c α) (β α)) s i j) t]
    rw [eq]
    exact integrable_finsetSum _ (fun α _ => (hint α).indicator measurableSet_Iio)

end RepulsiveChaos.StressRest
end
