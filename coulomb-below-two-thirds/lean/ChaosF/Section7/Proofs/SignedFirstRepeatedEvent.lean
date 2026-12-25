module

public import ChaosF.Section7.Proofs.SignedRetainedVisitTest
public import ChaosF.Section7.Proofs.SignedFirstRepeatedLabels
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- Positive repeated-source event for the actual ordered linear row.
Its tuple moment may be supplied by any of the four checked placements
of the near impulse. The root index order is the original `i,j,k`. -/
theorem signed_first_repeated_event {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (ha : L.I.a∈paddedWindow F.E.T pad)
    (hW : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n)
    (g : (Fin 3 → Phase) → ℝ) (hg : Measurable g)
    (G M : ℝ) (hG : 0 ≤ G) (hM : 0 ≤ M) (hcap : ∀ z, 0 ≤ g z ∧ g z ≤ G)
    (hmean : (∫ z : Fin 3 → Phase,
      signedSuffixVisitKernel F L A (z 0) (z 1)*signedSuffixH F L (z 0) (z 2)*g z
      ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ M) :
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ Q : Set (Config N), MeasurableSet Q ∧ ν Qᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈Q, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      ∀ w : (Fin 3 → Fin N) → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      (∑ t : Fin 3 → Fin N, if Function.Injective t then
        w t*(signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
          signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2))*g (Z ∘ t) else 0) ≤
        2*Real.exp 1*((N:ℝ)^3*M)+2*(n:ℝ)*3*(3*Λ^2*G) := by
  let q := fun z : Fin 3 → Phase =>
    signedSuffixVisitKernel F L A (z 0) (z 1)*signedSuffixH F L (z 0) (z 2)
  let kind : Fin 2 → SignedEdgeKind := ![.visit,.suffix]
  have hJ := signed_suffix_visit_kernel_meas L A pad h.env.flow ha hL.suffix hW
  have hH := signed_suffixH_meas L P Bs T pad Cf cf h hpad (signed_suffix_subset hL)
  have hPair (k : Fin 3) : Measurable (fun Z : Fin 3 → Phase => (Z 0,Z k)) :=
    (measurable_pi_apply (0:Fin 3)).prodMk (measurable_pi_apply k)
  have hJ' : Measurable (fun Z : Fin 3 → Phase => signedSuffixVisitKernel F L A (Z 0) (Z 1)) := by
    change Measurable (Function.uncurry (signedSuffixVisitKernel F L A) ∘ fun Z : Fin 3 → Phase => (Z 0,Z 1))
    exact hJ.comp (hPair 1)
  have hH' : Measurable (fun Z : Fin 3 → Phase => signedSuffixH F L (Z 0) (Z 2)) := by
    change Measurable (Function.uncurry (signedSuffixH F L) ∘ fun Z : Fin 3 → Phase => (Z 0,Z 2))
    exact hH.comp (hPair 2)
  have hq : Measurable q := hJ'.mul hH'
  have hJ0 (x y) : 0 ≤ signedSuffixVisitKernel F L A x y ∧ signedSuffixVisitKernel F L A x y ≤ 1 := by
    unfold signedSuffixVisitKernel
    split_ifs <;> norm_num
  have hH0 (x y) : 0 ≤ signedSuffixH F L x y ∧ signedSuffixH F L x y ≤ 1 :=
    ⟨signed_suffixH_nonneg _ _ _ _,min_le_left _ _⟩
  have hqC (z) : 0 ≤ q z ∧ q z ≤ 1 := by
    unfold q
    exact ⟨mul_nonneg (hJ0 _ _).1 (hH0 _ _).1,
      (mul_le_of_le_one_left (hH0 _ _).1 (hJ0 _ _).2).trans (hH0 _ _).2⟩
  have hfactor (Z : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Z A Λ S)
      (t : Fin 3 → Fin N) :
        (∏ j : Fin 2, signedRetainedEdge (F:=F) L A Z S (kind j) (t 0) (t j.succ)) ≤ q (Z ∘ t) := by
    rw [Fin.prod_univ_two]
    change signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
      signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2) ≤ _
    have hK : 0 ≤ signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2) := by
      unfold signedRetainedEdge signedReceiverMask
      split_ifs
      · exact (hH0 _ _).1
      · exact le_rfl
    exact mul_le_mul (signed_visit_row_le_actual L A Λ Z S hS _ _)
      (signed_suffix_mask_le_actual L A Z S _ _) hK (hJ0 _ _).1
  let parent : Fin 2 → Fin 3 := fun _ => 0
  let swap : Fin 2 → Bool := fun _ => false
  have hparent (i : Fin 2) : (parent i).val < i.val+1 := by unfold parent; omega
  have hfact' (Z : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Z A Λ S)
      (t : Fin 3 → Fin N) : (∏ j, if swap j then
      signedRetainedEdge (F:=F) L A Z S (kind j) (t j.succ) (t (parent j)) else
      signedRetainedEdge (F:=F) L A Z S (kind j) (t (parent j)) (t j.succ)) ≤ q (Z ∘ t) := by
    simpa only [swap,parent,Bool.false_eq_true,if_false] using hfactor Z S hS t
  obtain ⟨Q,hQ,hQp,hQt⟩ := signed_repeated_tuple_event L P Bs T pad Cf cf A Λ h hL hpad hA hΛ
    μ n hn parent hparent kind swap g q hg hq G M hG hM hcap hqC hfact' hmean
  refine ⟨Q,hQ,hQp,?_⟩
  intro Z hZ S hS w hw
  have he := hQt Z hZ S hS w hw
  have hk₀ : kind 0 = .visit := rfl
  have hk₁ : kind 1 = .suffix := rfl
  have hs₀ : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have hs₁ : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  simpa only [swap,parent,Bool.false_eq_true,if_false,Fin.prod_univ_two,
    hk₀,hk₁,hs₀,hs₁,show (2:ℕ)+1=3 by decide,show ((2:ℕ):ℝ)+1=3 by norm_num,show ∀ i j, signedRetainedEdge (F:=F) L A Z S .visit i j =
      signedVisitRow (F:=F) L A Z S i j from fun _ _ => rfl] using he

end ChaosF.S7
