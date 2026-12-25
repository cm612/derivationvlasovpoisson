module
public import ChaosF.Section4.Proofs.SquareExteriorPair

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- All exterior force differences of a retained label, with the
omitted sources left as an independent positive error. -/
theorem square_exterior_row {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hh : 0<I.h) (hd : 0<I.d) (he : 0<E.ε N) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (C : ℝ) (hC : 0<C)
    (hsec : ∀ x y : Pos,‖outForce χ E.ζ (E.ε N) I.d x-outForce χ E.ζ (E.ε N) I.d y‖≤
      C*‖x-y‖*((max I.d ‖x‖^3)⁻¹+(max I.d ‖y‖^3)⁻¹))
    (back : Bool) (s : Fin N → ℝ) (S : Finset (Fin N))
    (hs : ∀ i∈S,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖ ≤ s i)
    (i : Fin N) (hi : i∈S) :
    ∑ j∈univ.erase i,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i j≤
      C*I.h^2*(∑ j∈S,squareKernel I E Z back i j*(s i+s j))+I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i := by
  classical
  have heq : univ.erase i=(S.erase i)∪(Sᶜ.erase i) := by
    ext j; simp; tauto
  have hdis : Disjoint (S.erase i) (Sᶜ.erase i) := by
    apply Finset.disjoint_left.mpr
    intro j hj h'
    exact (mem_compl.mp (mem_of_mem_erase h')) (mem_of_mem_erase hj)
  rw [heq,sum_union hdis]
  unfold Step.miss Step.fdiff
  apply add_le_add_left
  have hz : squareKernel I E Z back i i=0 := by simp [squareKernel]
  rw [←sum_erase_add S _ hi,hz,zero_mul,add_zero,mul_sum]
  apply sum_le_sum
  intro j hj
  have hp := square_exterior_pair I E Z hE hZ ht hh hd he χ hχ C hC hsec back s i j (ne_of_mem_erase hj).symm
    (hs i hi) (hs j (mem_of_mem_erase hj))
  exact hp.trans_eq (by ring)
end ChaosF.Proofs
