module
public import ThermalChaos.Stop.Time.Closed
public import ThermalChaos.Stop.Shared.MarkPair
public import Mathlib.Topology.Order.Lattice

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

noncomputable def radialCap (a : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (max r (q N))⁻¹ - smoothGreen (.trap 1) a (r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

theorem radialCap_continuous (a : ℝ) (ha : 0<a) (N : ℕ) (hN : 2≤N) :
    Continuous (radialCap a N) := by
  have hq : 0<q N := by unfold q;positivity
  unfold radialCap
  exact ((continuous_id.max continuous_const).inv₀ (fun r=>ne_of_gt (hq.trans_le (le_max_right _ _)))).sub
    ((GreenProofs.ge_smooth (.trap 1) (by norm_num [ValidGeometry]) a ha).continuous.comp (continuous_id.smul continuous_const))

theorem hKernel_radial (g : Geometry) (a : ℝ) (ha : 0<a) (ha' : a<1/16)
    (N : ℕ) (hN : 2≤N) (z : Pos) :
    hKernel g a N z=radialCap a N (distance g z 0) := by
  let r := distance g z 0
  have hq : 0<q N := by unfold q;positivity
  let e : Pos := EuclideanSpace.single (0 : Fin 3) 1
  have he : ‖e‖=1 := by unfold e; simp [PiLp.norm_single]
  have hr0 : 0≤r := by cases g <;> unfold r distance <;> positivity
  by_cases hr : r=0
  · unfold hKernel radialCap
    change (if r=0 then (q N)⁻¹-smoothGreen (.trap 1) a 0 else _)=(max r (q N))⁻¹-smoothGreen (.trap 1) a (r • e)
    rw [if_pos hr,hr,max_eq_right hq.le,zero_smul]
  have hrp : 0<r := lt_of_le_of_ne hr0 (Ne.symm hr)
  have hshort : shortGreen g a z=r⁻¹-smoothGreen (.trap 1) a (r • e) := by
    have hnorm : ‖r • e‖=r := by rw [norm_smul,he,Real.norm_of_nonneg hr0,mul_one]
    cases g with
    | trap w =>
      have hz : ‖z‖=r := by simp [r,distance]
      have hz0 : z≠0 := by intro h;apply hr;rw [←hz,h,norm_zero]
      change euclidH a z=_
      rw [euclidH,if_neg hz0,invRadius,hz,GreenProofs.ge_smooth_radial_trap a ha z (r • e) (hz.trans hnorm.symm)]
    | torus =>
      have hz : ‖nearRepresentative z‖=r := by simp [r,distance]
      have hz0 : nearRepresentative z≠0 := by intro h;apply hr;rw [←hz,h,norm_zero]
      rw [GreenProofs.ge_short_nearRep a ha ha',euclidH,if_neg hz0,invRadius,hz,
        GreenProofs.ge_smooth_radial_trap a ha _ (r • e) (hz.trans hnorm.symm)]
  unfold hKernel radialCap jKernel
  change (if r=0 then _ else shortGreen g a z-max (1/r-(q N)⁻¹) 0)=(max r (q N))⁻¹-smoothGreen (.trap 1) a (r • e)
  rw [if_neg hr,hshort,one_div]
  by_cases h : r≤q N
  · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr (inv_anti₀ hrp h))]
    ring
  · have hh := le_of_not_ge h
    rw [max_eq_left hh,max_eq_right (sub_nonpos.mpr (inv_anti₀ hq hh))]
    ring

theorem Rval_tube_cont (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) (ha : 0<a)
    (ha' : a<1/16) (N : ℕ) (hN : 2≤N) (T : ℝ) :
    Continuous (fun p : (Icc (0:ℝ) T)×survivalDomain g s N T=>Rval g a (configPos (liveFlow g s p.1.val p.2.val))) := by
  let X := (Icc (0:ℝ) T)×survivalDomain g s N T
  let Y := fun p : X=>configPos (liveFlow g s p.1.val p.2.val)
  have hc (i : Fin N) : Continuous (fun p : X=>rowSum g a (Y p) i) := by
    have he (p : X) (j : Fin N) :
        hKernel g a N (((Y p) i).val-((Y p) j).val)=radialCap a N (pairDist g (Y p) i j) := by
      rw [hKernel_radial g a ha ha' N hN]
      cases g <;> simp [pairDist,distance]
    unfold rowSum
    simp_rw [he]
    exact continuous_const.mul (continuous_finsetSum _ fun j _=>
      (radialCap_continuous a ha N hN).comp (FlowProofs.fe_distance_on_tube g hg s N T i j))
  have hn : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have he (p : X) : Rval g a (Y p)=Finset.univ.sup' hn (fun i=>rowSum g a (Y p) i) := by
    unfold Rval
    rw [Finset.sup'_univ_eq_ciSup]
  change Continuous (fun p : X=>Rval g a (Y p))
  have heq : (fun p : X=>Rval g a (Y p))=(fun p=>Finset.univ.sup' hn (fun i=>rowSum g a (Y p) i)) := funext he
  rw [heq]
  exact Continuous.finset_sup'_apply hn (fun i _=>hc i)

theorem Rval_meas (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0<a) (ha' : a<1/16)
    (N : ℕ) : Measurable (Rval g a : (Fin N→Position g)→ℝ) := by
  unfold Rval
  exact Measurable.iSup (rowSum_meas_of g a N (hKernel_meas_even g hg a ha ha' N).1)

end ThermalChaos.StopProofs
