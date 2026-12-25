module
public import ChaosF.Section5.Proofs.CentralTupleBudget
public import ChaosF.Section5.Proofs.CentralCrossIncidence

@[expose] public section
namespace ChaosF.Proofs
open Set Classical Finset

/-- Transfer any adaptive tuple bound through a pointwise dominated
actual array; zero envelope entries use zero adaptive weight. -/
theorem central_tuple_adaptive {ι : Type} [Fintype ι] {N : ℕ}
    (support : ι→Finset (Fin N)) (V F : ι→ℝ) (hv : ∀ p,0≤F p ∧ F p≤V p)
    {m J : ℝ} (n d : ℕ) (hJ : 0≤J)
    (hInc : ∀ j,∑ p∈univ.filter (fun p=>j∈support p),F p≤J)
    (hTest : FutureTupleBudget support V m n d) :
    ∑ p,F p≤2*Real.exp 1*m+2*(n:ℝ)*d*J := by
  let w := fun p=>if 0<V p then F p/V p else 0
  have hw (p : ι) : 0≤w p ∧ w p≤1 := by
    unfold w
    split
    · exact ⟨div_nonneg (hv p).1 (by linarith), (div_le_one (by assumption)).mpr (hv p).2⟩
    · norm_num
  have he (p : ι) : w p*V p=F p := by
    unfold w
    split
    · exact div_mul_cancel₀ _ (by linarith)
    · have hh := hv p
      linarith
  have h := hTest w hw J hJ (fun j=>by simp_rw [he]; exact hInc j)
  simpa only [he] using h

noncomputable def centralQuadActual {N : ℕ} (X D Z : Fin N→Fin N→ℝ) (cross : Bool)
    (p : FutureQuad N) : ℝ :=
  if centralDistinct p then X p.1 p.2.1*D p.1 p.2.2.1*
    Z (if cross then p.2.1 else p.1) p.2.2.2 else 0

/-- Four distinct actual labels, with arbitrary adaptive receiving
row masks and a symmetric degree-incidence envelope. -/
theorem central_quad_apply {α : Type} {N : ℕ} (w : Fin N→α) (W B C : α→α→ℝ)
    (X D Z R : Fin N→Fin N→ℝ)
    (hX : ∀ i j,0≤X i j ∧ X i j≤W (w i) (w j))
    (hD : ∀ i k,0≤D i k ∧ D i k≤B (w i) (w k))
    (hZ : ∀ i k,0≤Z i k ∧ Z i k≤C (w i) (w k))
    (hR : ∀ i k,0≤R i k ∧ D i k≤R i k ∧ Z i k≤R i k)
    (hXs : ∀ i j,X i j=X j i) (hRs : ∀ i j,R i j=R j i)
    {J L : ℝ} (hJ : 0≤J) (hL : 0≤L)
    (hXr : ∀ i,∑ j,X i j≤J) (hRr : ∀ i,∑ j,R i j≤L)
    (cross : Bool) (m : ℝ) (n : ℕ)
    (hTest : FutureTupleBudget futureQuadSupport (fun p=>centralQuadTerm W B C cross p w) m n 4) :
    (∑ p,centralQuadActual X D Z cross p)≤2*Real.exp 1*m+32*(n:ℝ)*J*L^2 := by
  let F := centralQuadActual X D Z cross
  have hFn (p : FutureQuad N) : 0≤F p := by
    unfold F centralQuadActual
    split
    · exact mul_nonneg (mul_nonneg (hX _ _).1 (hD _ _).1) (hZ _ _).1
    · exact le_rfl
  have hFb (p : FutureQuad N) : F p≤centralQuadTerm W B C cross p w := by
    unfold F centralQuadActual centralQuadTerm
    split
    · exact mul_le_mul (mul_le_mul (hX _ _).2 (hD _ _).2 (hD _ _).1 ((hX _ _).1.trans (hX _ _).2))
        (hZ _ _).2 (hZ _ _).1 (mul_nonneg ((hX _ _).1.trans (hX _ _).2) ((hD _ _).1.trans (hD _ _).2))
    · exact le_rfl
  have hFr (p : FutureQuad N) : F p≤X p.1 p.2.1*R p.1 p.2.2.1*R (if cross then p.2.1 else p.1) p.2.2.2 := by
    unfold F centralQuadActual
    split
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hR _ _).2.1 (hX _ _).1) (hR _ _).2.2 (hZ _ _).1
        (mul_nonneg (hX _ _).1 (hR _ _).1)
    · exact mul_nonneg (mul_nonneg (hX _ _).1 (hR _ _).1) (hR _ _).1
  have hInc (j : Fin N) : ∑ p∈univ.filter (fun p=>j∈futureQuadSupport p),F p≤4*J*L^2 := by
    apply (sum_le_sum fun p _=>hFr p).trans
    cases cross
    · exact future_star_incidence X R J L hJ hL (fun i j=>(hX i j).1) (fun i j=>(hR i j).1) hXs hRs hXr hRr j
    · exact central_cross_incidence X R J L hJ hL (fun i j=>(hX i j).1) (fun i j=>(hR i j).1) hXs hRs hXr hRr j
  exact (central_tuple_adaptive futureQuadSupport (fun p=>centralQuadTerm W B C cross p w) F
    (fun p=>⟨hFn p,hFb p⟩) n 4 (show 0≤4*J*L^2 by positivity) hInc hTest).trans_eq (by ring)

end ChaosF.Proofs
