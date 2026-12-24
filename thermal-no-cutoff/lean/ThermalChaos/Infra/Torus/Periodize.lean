module

public import ThermalChaos.Infra.Torus.Cutoff
public import ThermalChaos.Infra.Torus.Prelude

/-! Periodization on the covering Euclidean space.

Provenance (Part E copy): from Part C `VPFPChaos/Infra/Torus/Periodize.lean` (read-only source); namespace `VPFPChaos.Torus` changed to `ThermalChaos.Torus`, Part C imports replaced by the Part E prelude and geometry. Declarations: periodize, periodize_periodic, translate_norm_far, periodize_eq_translate, periodize_near_zero, periodize_at_translate, periodize_at_zero, periodize_contDiffAt, laplacian_translate, periodize_laplacian, centeredCell, centeredCell_fundamental, unitCell_fundamental, centeredCell_measurable, unitCell_measurable, unitCell_volume, off_center_far, periodize_centered, periodize_integrableOn, periodize_integral.
-/

@[expose] public section

namespace ThermalChaos.Torus

open CoulombCutoff MeasureTheory InnerProductSpace Set
open scoped Topology ENNReal

/-- Periodize a function supported in the radius-1/4 ball. At each
point at most one lattice translate contributes. -/
noncomputable def periodize (f : Pos → ℝ) (x : Pos) : ℝ :=
  ∑' n : latticeSub, f (x-(n:Pos))

theorem periodize_periodic (f : Pos → ℝ) (x y : Pos) (hy : y ∈ lattice) :
    periodize f (x+y) = periodize f x := by
  let e : latticeSub ≃ latticeSub := Equiv.addRight ⟨y,hy⟩
  unfold periodize
  rw [← e.tsum_eq (fun n : latticeSub => f (x+y-(n:Pos)))]
  apply tsum_congr
  intro n
  change f (x+y-((n:Pos)+y)) = _
  congr 1
  abel

private theorem translate_norm_far {x : Pos} {m n : latticeSub} (hmn : m ≠ n)
    (hx : ‖x-(n:Pos)‖ < 1/3) : (1:ℝ)/4 < ‖x-(m:Pos)‖ := by
  have hd : (n:Pos)-(m:Pos) ≠ 0 := by
    intro h
    exact hmn (Subtype.ext (sub_eq_zero.mp h).symm)
  have h1 := ThermalChaos.lattice_norm_ge ((n:Pos)-(m:Pos))
    (latticeSub.sub_mem n.2 m.2) hd
  have h2 := norm_sub_le (x-(m:Pos)) (x-(n:Pos))
  rw [show x-(m:Pos)-(x-(n:Pos)) = (n:Pos)-(m:Pos) by abel] at h2
  linarith only [h1,h2,hx]

private theorem periodize_eq_translate (f : Pos → ℝ) (hf : ∀ y, 1/4 < ‖y‖ → f y = 0)
    {x : Pos} {n : latticeSub} (hx : ‖x-(n:Pos)‖ < 1/3) :
    periodize f x = f (x-(n:Pos)) := by
  unfold periodize
  exact tsum_eq_single n (fun m hm => hf _ (translate_norm_far hm hx))

theorem periodize_near_zero (f : Pos → ℝ) (hf : ∀ y, 1/4 < ‖y‖ → f y = 0)
    {x : Pos} (hx : ‖x‖ < 1/3) : periodize f x = f x := by
  simpa using periodize_eq_translate f hf (n := 0) (by simpa using hx)

private theorem periodize_at_translate (f : Pos → ℝ) (hf : ∀ y, 1/4 < ‖y‖ → f y = 0)
    {x : Pos} {n : latticeSub} (hx : ‖x-(n:Pos)‖ < 1/3) :
    periodize f =ᶠ[𝓝 x] fun y => f (y-(n:Pos)) := by
  filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
    continuous_const).mem_nhds hx] with y hy
  exact periodize_eq_translate f hf hy

private theorem periodize_at_zero (f : Pos → ℝ) (hf : ∀ y, 1/4 < ‖y‖ → f y = 0)
    {x : Pos} (hx : ∀ n : latticeSub, ¬ ‖x-(n:Pos)‖ < 1/3) :
    periodize f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 1/24)] with y hy
  have hdy : ‖x-y‖ < 1/24 := by
    rw [← dist_eq_norm,dist_comm]
    exact hy
  have hz (n : latticeSub) : f (y-(n:Pos)) = 0 := by
    apply hf
    have h := norm_add_le (x-y) (y-(n:Pos))
    rw [show x-y+(y-(n:Pos)) = x-(n:Pos) by abel] at h
    linarith only [h,hdy,le_of_not_gt (hx n)]
  simp [periodize,hz]

theorem periodize_contDiffAt (f : Pos → ℝ) {n : ℕ∞} (hf : ∀ y, 1/4 < ‖y‖ → f y = 0)
    (x : Pos) (hc : ∀ m : latticeSub, ContDiffAt ℝ n f (x-(m:Pos))) :
    ContDiffAt ℝ n (periodize f) x := by
  by_cases hx : ∃ m : latticeSub, ‖x-(m:Pos)‖ < 1/3
  · obtain ⟨m,hm⟩ := hx
    exact ((hc m).comp x (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
      (periodize_at_translate f hf hm)
  · have hz : ∀ m : latticeSub, ¬ ‖x-(m:Pos)‖ < 1/3 := fun m hm => hx ⟨m,hm⟩
    exact contDiffAt_const.congr_of_eventuallyEq (periodize_at_zero f hf hz)

theorem laplacian_translate (f : Pos → ℝ) (x y : Pos) :
    Laplacian.laplacian (fun z => f (z-y)) x = Laplacian.laplacian f (x-y) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_comp_sub]

theorem periodize_laplacian (f F : Pos → ℝ) (hf : ∀ y, 1/4 < ‖y‖ → f y = 0)
    (hF : ∀ y, 1/4 < ‖y‖ → F y = 0)
    (x : Pos) (hΔ : ∀ m : latticeSub, Laplacian.laplacian f (x-(m:Pos)) = F (x-(m:Pos))) :
    Laplacian.laplacian (periodize f) x = periodize F x := by
  by_cases hx : ∃ m : latticeSub, ‖x-(m:Pos)‖ < 1/3
  · obtain ⟨m,hm⟩ := hx
    rw [(InnerProductSpace.laplacian_congr_nhds (periodize_at_translate f hf hm)).eq_of_nhds,
      laplacian_translate,hΔ m,periodize_eq_translate F hF hm]
  · have hz : ∀ m : latticeSub, ¬ ‖x-(m:Pos)‖ < 1/3 := fun m hm => hx ⟨m,hm⟩
    rw [(InnerProductSpace.laplacian_congr_nhds (periodize_at_zero f hf hz)).eq_of_nhds,
      InnerProductSpace.laplacian_const,(periodize_at_zero F hF hz).eq_of_nhds]
    rfl

/-- The centered half-open cell. -/
def centeredCell : Set Pos := {x | ∀ i, x i ∈ Ico (-(1/2:ℝ)) (1/2)}

theorem centeredCell_fundamental : IsAddFundamentalDomain latticeSub centeredCell volume :=
  box_isAddFundamentalDomain _ (fun _ => measurableSet_Ico)
    (fun _ t => exists_unique_shift_Ico (-(1/2)) (1/2) t (by norm_num))

theorem unitCell_fundamental : IsAddFundamentalDomain latticeSub (cell) volume := by
  rw [ThermalChaos.cell_torus_eq]
  exact box_isAddFundamentalDomain _ (fun _ => measurableSet_Ico)
    (fun _ t => exists_unique_shift_Ico 0 1 t (by norm_num))

theorem centeredCell_measurable : MeasurableSet centeredCell :=
  measurableSet_box _ (fun _ => measurableSet_Ico)

theorem unitCell_measurable : MeasurableSet (cell) := by
  rw [ThermalChaos.cell_torus_eq]
  exact measurableSet_box _ (fun _ => measurableSet_Ico)

theorem unitCell_volume : volume (cell) = 1 := by
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  rw [← hmp.map_eq,Measure.map_apply hmp.measurable unitCell_measurable]
  rw [show (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos) ⁻¹' cell =
      Set.pi univ (fun _ : Fin 3 => Ico (0:ℝ) 1) by ext x; simp [cell,Set.mem_Ico]]
  rw [volume_pi_pi]
  simp

private theorem off_center_far {x : Pos} (hx : x ∈ centeredCell) (n : latticeSub) (hn : n ≠ 0) :
    (1:ℝ)/4 < ‖x-(n:Pos)‖ := by
  obtain ⟨i,hi⟩ : ∃ i, (n:Pos) i ≠ 0 := by
    by_contra! h
    apply hn
    apply Subtype.ext
    ext i
    exact h i
  obtain ⟨m,hm⟩ := n.2 i
  have hm0 : m ≠ 0 := by
    intro he
    exact hi (by simp [hm,he])
  have ha : |(m:ℝ)| ≥ 1 := by exact_mod_cast Int.one_le_abs hm0
  have hxi : |x i| ≤ 1/2 := abs_le.mpr ⟨(hx i).1,(hx i).2.le⟩
  have hc : |(x-(n:Pos)) i| ≤ ‖x-(n:Pos)‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x-(n:Pos)) i
  rw [PiLp.sub_apply,hm] at hc
  have hb := abs_sub_abs_le_abs_sub (m:ℝ) (x i)
  rw [abs_sub_comm] at hb
  linarith only [ha,hb,hxi,hc]

theorem periodize_centered (f : Pos → ℝ) (hf : ∀ y, 1/4 < ‖y‖ → f y = 0) :
    EqOn (periodize f) f centeredCell := by
  intro x hx
  unfold periodize
  rw [tsum_eq_single (0:latticeSub) (fun m hm => hf _ (off_center_far hx m hm))]
  simp

theorem periodize_integrableOn (f : Pos → ℝ) (hf : ∀ y, 1/4 < ‖y‖ → f y = 0)
    (hI : Integrable f) : IntegrableOn (periodize f) (cell) := by
  have hp (n : latticeSub) (x : Pos) : periodize f (n +ᵥ x) = periodize f x := by
    change periodize f ((n:Pos)+x) = _
    rw [add_comm]
    exact periodize_periodic f x n n.2
  rw [unitCell_fundamental.integrableOn_iff centeredCell_fundamental hp]
  exact (integrableOn_congr_fun (periodize_centered f hf) centeredCell_measurable).2 hI.integrableOn

theorem periodize_integral (f : Pos → ℝ) (hf : ∀ y, 1/4 < ‖y‖ → f y = 0) :
    (∫ x in cell, periodize f x) = ∫ x, f x := by
  have hp (n : latticeSub) (x : Pos) : periodize f (n +ᵥ x) = periodize f x := by
    change periodize f ((n:Pos)+x) = _
    rw [add_comm]
    exact periodize_periodic f x n n.2
  calc
    _ = ∫ x in centeredCell, periodize f x :=
      unitCell_fundamental.setIntegral_eq centeredCell_fundamental hp
    _ = ∫ x in centeredCell, f x := setIntegral_congr_fun centeredCell_measurable (periodize_centered f hf)
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      apply hf
      by_contra! h
      apply hx
      intro i
      have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact ⟨by linarith only [(abs_le.mp hi).1,h],by linarith only [(abs_le.mp hi).2,h]⟩

end ThermalChaos.Torus
