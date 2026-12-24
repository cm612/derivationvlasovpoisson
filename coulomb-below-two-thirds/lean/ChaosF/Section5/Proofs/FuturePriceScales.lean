module
public import ChaosF.Section5.Proofs.FutureJointSameWide
public import ChaosF.Section5.Proofs.FutureScaleSetup

@[expose] public section
namespace ChaosF.Proofs
open Set Finset

/-- The two inner near radii have exactly the order used by the
incidence estimate: every d-edge is a near edge. -/
theorem future_price_scales (N : ℕ) (hN : 2≤N) :
    scd N≤dPlus (scH N) N ∧ dPlus (scH N) N≤scH N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have he : dPlus (scH N) N=(N:ℝ)^(-(1-260880*eta)/2) := by
    unfold dPlus scH powScale
    nth_rw 1 [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hn,← Real.rpow_mul hn.le]
    congr 1
    ring
  rw [he]
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le hn1 <;> norm_num [scH,scd,powScale,eta]

/-- Both price parameters lie between N⁻¹ and 4L² for any near edge
on the frozen source list. -/
theorem future_price_range {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (I : Step N) (hI : I.Inner) (ht : I.InTime E.T)
    (back : Bool) (Z : Config N) (S : Finset (Fin N)) (Λ : ℝ)
    (hP : I.Prices E back Λ S Z) (i j : Fin N) (hi : i∈S) (hj : j∈S)
    (hnear : I.near E back (Z i) (Z j)) :
    let y := I.pr E back (Z i) (Z j)
    let u := I.pu E back (Z i) (Z j)
    (N:ℝ)⁻¹≤y ∧ y≤I.h ∧ (N:ℝ)⁻¹≤u ∧ u≤ 4*logScale N^2 ∧ y≤I.h*u := by
  intro y u
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨hh,_,_,_,_,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N hN
  have hIh : 0<I.h := hI.1 ▸ hh
  have hIh1 : I.h≤1 := hI.1 ▸ hh1
  obtain ⟨hy,t,ht',he⟩ := future_price_min hE (by omega) I ht back (Z i) (Z j)
  have hcore : (N:ℝ)⁻¹≤E.ε N := by
    unfold Env.ε coreRadius
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.beta.2])
  have hly : (N:ℝ)⁻¹≤y := hcore.trans (by unfold y; rw [he]; exact le_max_left _ _)
  have hhy : y≤I.h := hnear.trans (by rw [hI.1]; exact (future_price_scales N hN).2)
  have hlu : 0<u := (div_pos hy hIh).trans_le (le_max_right _ _)
  have hyu : y≤I.h*u := by
    have h := (div_le_iff₀ hIh).mp (show y/I.h≤u from le_max_right _ _)
    simpa [mul_comm] using h
  have hll : y≤u := hyu.trans (mul_le_of_le_one_left hlu.le hIh1)
  have hlog := mid_logScale_one_le N hN
  have hu1 : y/I.h≤1 := (div_le_one hIh).2 hhy
  have huv : ‖(Z i).2-(Z j).2‖≤2*logScale N^2 := (norm_sub_le _ _).trans (by linarith [hP.speed i hi,hP.speed j hj])
  refine ⟨hly,hhy,hly.trans hll,?_,hyu⟩
  unfold u Step.pu
  exact max_le (huv.trans (by nlinarith [sq_nonneg (logScale N)])) (hu1.trans (by nlinarith))
end ChaosF.Proofs
