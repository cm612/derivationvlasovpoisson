module

public import RieszChaos.ProofsB.Cut.AsmVisitEdge
public import RieszChaos.ProofsB.Cut.AsmMovingSplit
public import RieszChaos.ProofsB.Cut.PathField
public import RieszChaos.ProofsB.Cut.SwcDerivative

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem cut_asm_reference_line_eq (D : CutTrial) (s : ℝ) {N : ℕ}
    (i k : Fin N) (Z : Config N) :
    let Y := position (Z i)-position (Z k)
    let W := velocity (Z i)-velocity (Z k)
    let g := rieszField D.α D.g s (position (Z i)) - rieszField D.α D.g s (position (Z k))
    ∀ t : ℝ,
      switchC D.χ D.row N ((Z+t • cut_asm_reference D s Z) i) ((Z+t • cut_asm_reference D s Z) k) =
        smoothExtend D.χ ((1/4:ℝ)*switchMinimum D.row N (Y+t • W) (W+t • g)) := by
  intro Y W g
  intro t
  let V := cut_asm_reference D s Z
  have hx : position ((Z+t • V) i)-position ((Z+t • V) k) = Y+t • W := by
    change (Z i).1+t • (Z i).2-((Z k).1+t • (Z k).2) =
      ((Z i).1-(Z k).1)+t • ((Z i).2-(Z k).2)
    rw [smul_sub]
    abel
  have hv : velocity ((Z+t • V) i)-velocity ((Z+t • V) k) = W+t • g := by
    change (Z i).2+t • rieszField D.α D.g s (Z i).1-
      ((Z k).2+t • rieszField D.α D.g s (Z k).1) = W+t • g
    dsimp [W,g,position,velocity]
    rw [smul_sub]
    abel
  unfold switchC
  rw [hx,hv,smoothExtend_eq_chi_of_nonneg D.hχ (by
    have hh := swi_minimum_nonneg D.row N (Y+t • W) (W+t • g)
    positivity)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 780000 in
/-- The reference edge on the actual configuration-space derivative. -/
theorem cut_asm_ref_switch_edge (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ (i k : Fin N) (Z : Config N),
        signm D.row N*|fderiv ℝ (fun Z' : Config N =>
          switchC D.χ D.row N (Z' i) (Z' k)) Z (cut_asm_reference D s Z)| ≤
        C*switchS D.row N (Z i) (Z k)*(1+‖velocity (Z i)-velocity (Z k)‖) := by
  obtain ⟨K,hK,hK'⟩ := hg.field_boundedLipschitz.lipschitz
  obtain ⟨C,hC,hC'⟩ := cut_asm_ref_edge_rel D.hχ D.row D.hrow K hK
  refine ⟨C,hC,?_⟩
  intro N hN s hs i k Z
  let V := cut_asm_reference D s Z
  let c (X : Config N) := switchC D.χ D.row N (X i) (X k)
  let Y := position (Z i)-position (Z k)
  let W := velocity (Z i)-velocity (Z k)
  let g := rieszField D.α D.g s (position (Z i)) - rieszField D.α D.g s (position (Z k))
  have hg' : ‖g‖ ≤ K*‖Y‖ := by
    simpa [g,Y,position,velocity,phaseDist,phaseNorm,phaseNormSq] using
      hK' s hs (position (Z i),0) (position (Z k),0)
  obtain ⟨A,hA,hAb⟩ := hC' N hN Y W g hg'
  have hcont : DifferentiableAt ℝ c Z :=
    (cut_swc_edge_derivative D.hχ D.row hN i k Z (fun _ => 0)).1
  have hline : HasDerivAt (fun t : ℝ => Z+t • V) V 0 := by
    simpa only [id_eq,one_smul,zero_add,Pi.add_def] using
      (hasDerivAt_const 0 Z).add ((hasDerivAt_id (0:ℝ)).smul_const V)
  have hD' : HasDerivAt (fun t : ℝ => c (Z+t • V)) (fderiv ℝ c Z V) 0 :=
    hcont.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hfun : (fun t : ℝ => c (Z+t • V)) = fun t => smoothExtend D.χ ((1/4:ℝ)*
      switchMinimum D.row N (Y+t • W) (W+t • g)) :=
    funext (cut_asm_reference_line_eq D s i k Z)
  change signm D.row N * |fderiv ℝ c Z V| ≤ _
  rw [← hD'.deriv,hfun,hA.deriv]
  exact hAb

end RieszChaos.ProofsB
