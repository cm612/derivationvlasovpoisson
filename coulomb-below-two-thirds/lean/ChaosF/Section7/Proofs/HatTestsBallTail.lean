module

public import ChaosF.Section7.Proofs.HatTestsLocalVisitProbe
public import ChaosF.Section3.Proofs.SparseCells
public import ChaosF.Section7.Proofs.HatTestsVisitTail

/-! # Uniform tail for fine visits from any finite union of launch balls -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_ball_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ Bc : ℝ) (mc : ℕ) (hκ : 0 < κ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → ∀ {Λ : ℝ}, OutRestart P F L Λ →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ A : Finset Pos, ∀ k : ℕ,
      let R₀ := (250000/gz 2 N)*(Bc*logScale N^mc)
      let Z := fun q : Config N × (Fin N → Pos) => shift q.1 q.2
      curJointLaw F N L.I.a {q | ∃ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ x ∈ A, ‖(Z q (M e 0)).1-x‖ ≤ 2*logScale N^3*L.I.h ∧
          hatRowOK F L R₀ q.1 (M e 0) (M e 1) ∧ spd F L false (Z q) (M e 0) (M e 1) ≤ 4*logScale N^2 ∧
          Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
            if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
            κ z (Icc L.I.b L.T') (M e 0) (M e 1)} ≤
        ENNReal.ofReal ((C*logScale N^17*(A.card:ℝ)*(1+N*L.I.h^3*(N*scTau N*z^2)))^k / k.factorial) := by
  by_cases hCf : 0 ≤ Cf
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ h => False.elim (hCf h.env.data.C_pos.le)⟩
  by_cases hp : 0 < pad
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ h => False.elim (hp h.env.data.pad_pos)⟩
  obtain ⟨K,hK,H⟩ := hat_tests_local_visit_probe Cf hCf
  obtain ⟨D,Dh,hD,hDh,N₁,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  obtain ⟨N₂,h₂⟩ := hat_tests_outer_budgets Cf κ K Bc hCf hκ Bs mc
  obtain ⟨N₃,h₃⟩ := cur_shift_launch_scales Cf pad hp Bs
  obtain ⟨N₄,h₄⟩ := signed_incr_absolute_scales
  let C₁ := 1024*D*(volume (ball (0:Pos) 1)).toReal*1001
  let C₂ := 216*Dh*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*20^2*5^4
  let C := 1+432*C₁*C₂*κ^2*Dh*coarseMassK Cf cf
  have hC : 0 < C := by unfold C C₁ C₂; positivity [coarseMassK_nonneg Cf cf hCf,hCf]
  refine ⟨C,hC,N₁+N₂+N₃+N₄,?_⟩
  intro F N L hn h Λ hOut z hz A k R₀ Z
  obtain ⟨hhat,hprob,_,hdom,hcap,hzero,hunit⟩ := hden F N L.I.a (by omega) h
  obtain ⟨hK₀,hrow,hrR,hsmall,hshift,hshiftR,hshiftV,hsize⟩ := h₂ N (by omega) h.two L hOut.2.1
  obtain ⟨_,_,_,hexp,hgeom,hd,hs,_,hRbf,hτ₁,hτpad,hτsmall,hRτ,_,_,_,_,_,_⟩ :=
    h₃ N (by omega) F.E.β h.env.beta
  have hΓ := (h₄ N (by omega) h.two).2.1
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hn₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hτs : scTau N ≤ min 1 (pad/2) := le_min (by linarith) hτpad
  have hRH : scRf N ≤ L.I.h := by
    rw [hOut.2.1.1]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hl0 : 0 ≤ l := by linarith
  let U := 2*l^2
  have hBf : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hU : scBf N/4 ≤ U := by unfold U; nlinarith [sq_nonneg (l-1)]
  have hxR : 2*(κ*z) ≤ scRf N/2 := by nlinarith [hz.2]
  have hUsize := hsize.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by norm_num)) hτ.le)
  let R := l^3*L.I.h
  have hRR : scRf N ≤ R := hRH.trans (le_mul_of_one_le_left (hR.le.trans hRH) (one_le_pow₀ hl))
  have hR0 : 0 ≤ R := hR.le.trans hRR
  let inRegion := fun w : Phase => ∃ x ∈ A, ‖w.1-x‖ ≤ 2*R
  let V := {w : Phase | ∃ x ∈ A, ‖w.1-x‖ ≤ 3*R}
  let v := A.card*Dh*coarseMassK Cf cf*(3*R)^3
  have hv : 0 ≤ v := by unfold v; positivity [coarseMassK_nonneg Cf cf hCf]
  have hV : MeasurableSet V := by
    have he : V = ⋃ x ∈ A, {w : Phase | ‖w.1-x‖ ≤ 3*R} := by ext; simp [V]
    rw [he]
    exact A.measurableSet_biUnion fun x _ => measurableSet_le
      (measurable_fst.sub measurable_const).norm measurable_const
  have hVmass : F.hatLaw N L.I.a V ≤ ENNReal.ofReal v :=
    hat_tests_hat_ball_union L.I.a P Bs T pad Cf cf h (F.hatLaw N L.I.a) Dh hDh.le hdom A (3*R) (by positivity)
  have hReg (Zh : Config N) (ξ : Fin N → Pos) (i : Fin N) (hξ : ‖ξ i‖ ≤ 1)
      (hw : inRegion (shift Zh ξ i)) : Zh i ∈ V := by
    obtain ⟨x,hx,hxw⟩ := hw
    refine ⟨x,hx,?_⟩
    have he : (Zh i).1-x = ((shift Zh ξ i).1-x)+(scRf N • ξ i) := by unfold shift; simp; abel
    rw [he]
    have hh := norm_add_le ((shift Zh ξ i).1-x) (scRf N • ξ i)
    rw [norm_smul,Real.norm_of_nonneg hR.le] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hξ hR.le])
  have H' := H L χ P hP Bs T pad cf hχ h hOut.1 hOut.2.1 hτ hτs hR hRτ hsmall hexp hgeom
    κ z hκ (hε.trans_le hz.1) hxR hd (hs.trans (by linarith)) hRbf R₀ hK₀ hrow hΓ hshift hshiftR hshiftV
    hτpad (hτsmall.trans (by norm_num)) U hU hUsize D Dh hD.le hDh.le hhat hdom hprob hcap hzero hunit
    V hV v hv hVmass inRegion hReg k
  refine (measure_mono (fun q hq => ?_)).trans (H'.trans ?_)
  · obtain ⟨M,hM,he⟩ := hq
    refine ⟨M,hM,fun e => ?_⟩
    obtain ⟨x,hx,hxr,hrow,hvel,hfine⟩ := he e
    refine ⟨⟨x,hx,?_⟩,hrow,?_,hfine⟩
    · exact hxr.trans_eq (by unfold R l; ring)
    · exact hvel.trans_eq (by unfold U l; ring)
  · apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity [hCf,coarseMassK_nonneg Cf cf hCf])
    have he : C₁*C₂*κ^2*((N:ℝ)^2*scTau N*z^2*U^4)*v =
        (432*C₁*C₂*κ^2*Dh*coarseMassK Cf cf)*l^17*A.card*(N*L.I.h^3*(N*scTau N*z^2)) := by
      unfold U v R
      ring
    change C₁*C₂*κ^2*((N:ℝ)^2*scTau N*z^2*U^4)*v ≤ _
    rw [he]
    have hh : 0 ≤ L.I.h := hR.le.trans hRH
    gcongr <;> first | exact le_add_of_nonneg_left zero_le_one | unfold C; linarith

end ChaosF.Proofs
