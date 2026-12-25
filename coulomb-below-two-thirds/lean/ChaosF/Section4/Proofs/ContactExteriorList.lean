module
public import ChaosF.Section4.Proofs.ContactExteriorPosition
public import ChaosF.Section4.Proofs.ContactExteriorDisplacement
public import ChaosF.Section4.Proofs.SquareExteriorSecant

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The integrated regular-source error on the exterior row is paid by
the geometric position error and the already established row bound. -/
theorem contact_exterior_list_row {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hh : 0<I.h) (hd : 0<I.d) (he : 0<E.ε N) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (C : ℝ) (hC : 0<C)
    (hsec : ∀ x y : Pos,‖outForce χ E.ζ (E.ε N) I.d x-outForce χ E.ζ (E.ε N) I.d y‖≤
      C*‖x-y‖*((max I.d ‖x‖^3)⁻¹+(max I.d ‖y‖^3)⁻¹))
    (S : Finset (Fin N)) (Λ δ : ℝ) (hδ : 0≤δ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (back : Bool) (i : Fin N) (hi : i∈S) :
    ∑ j∈univ.erase i,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i j≤
      4*C*I.h*δ*Λ*(charge N/I.d^3)+I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i := by
  have heq : univ.erase i=(S.erase i)∪(Sᶜ.erase i) := by ext j; simp; tauto
  have hdis : Disjoint (S.erase i) (Sᶜ.erase i) := by
    apply Finset.disjoint_left.mpr
    intro j hj h'
    exact (mem_compl.mp (mem_of_mem_erase h')) (mem_of_mem_erase hj)
  rw [heq,sum_union hdis]
  apply add_le_add_left
  have hrow := square_kernel_row I E Z hE hZ ht hh hd back S Λ δ m₁ hlist i hi
  calc
    _ ≤ ∑ j∈S.erase i,C*I.h*squareKernel I E Z back i j*(δ+δ) := by
      apply sum_le_sum
      intro j hj
      exact contact_exterior_pos_pair I E Z hE hZ ht hh hd he χ hχ C hC hsec back (fun _=>δ) i j
        (ne_of_mem_erase hj).symm (fun u hu=>hlist.error i hi u hu back) (fun u hu=>hlist.error j (mem_of_mem_erase hj) u hu back)
    _ = (2*C*I.h*δ)*(∑ j∈S.erase i,squareKernel I E Z back i j) := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ ≤ (2*C*I.h*δ)*(∑ j∈S,squareKernel I E Z back i j) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _=>square_kernel_nonneg I E Z ht hh hd back i j)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrow (by positivity)).trans_eq (by ring)

theorem contact_exterior_displacement_bound {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hN : 2≤N) (hh : 0<I.h) (hd : 0<I.d) (he : 0<E.ε N) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (C : ℝ) (hC : 0<C) (hsec : ∀ x y : Pos,‖outForce χ E.ζ (E.ε N) I.d x-outForce χ E.ζ (E.ε N) I.d y‖≤
      C*‖x-y‖*((max I.d ‖x‖^3)⁻¹+(max I.d ‖y‖^3)⁻¹))
    (S : Finset (Fin N)) (Λ δ : ℝ) (hδ : 0≤δ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (back : Bool) (i : Fin N) (hi : i∈S)
    (A M : ℝ)
    (hExt : ∀ t∈Icc I.a I.b,‖impulseVec I.h (I.from' back) t (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ i)‖≤A)
    (hMiss : I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i≤M) :
    ∀ t∈Icc I.a I.b,‖∫ u in (I.from' back)..t,(t-u)•((∑ k∈univ.erase i,charge N • outForce χ E.ζ (E.ε N) I.d ((Z u i).1-(Z u k).1))-
      ChaosF.E E.f u (I.ref E Z back u i).1)‖≤I.h*(A+4*C*I.h*δ*Λ*(charge N/I.d^3)+M) := by
  intro t ht'
  have hrow := contact_exterior_list_row I E Z hE hZ ht hh hd he χ hχ C hC hsec S Λ δ hδ m₁ hlist back i hi
  have h := contact_exterior_displacement I E hE ht hN hh χ hχ hd he Z hZ back t ht' i
  exact h.trans ((mul_le_mul_of_nonneg_right (add_le_add (hExt t ht') (hrow.trans (add_le_add_right hMiss _))) hh.le).trans_eq (by ring))
end ChaosF.Proofs
