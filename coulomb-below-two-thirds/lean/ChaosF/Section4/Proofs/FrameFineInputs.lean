module
public import ChaosF.Section4.Proofs.FrameFineRestartData

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory

/-- Exact contact_count statement, passed explicitly to avoid importing
Frame (which contains the theorem being assembled). -/
def FrameContactCountInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos),
    ∃ C : ℝ,0<C ∧ ∃ m mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r→∀ l<nSteps (blockLen T N) te,
        ∑ j∈(range (nSteps (innerLen T N) te)).filter (fun j=>j/(nOuter T N*nInner T N)=l),
          (((R.inner E Z te j).touched Z).card:ℝ)≤C*logScale N^m*(likelihoodScale N*(1+scBigH N/hc' N))

/-- Intermediate target of the local predictor assembly. The final
Frame.fine_work theorem is established only once this proposition is
proved from the nodes of Sections 6 and 7. Constants of the retained
list precede the constants of the further sublist, as in the frozen
statement. -/
def FrameFineLocalInput : Prop :=
  ∀ (Bs : ℕ→ℝ) (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos),
    ∃ C : ℝ,0<C ∧ ∃ m m₁ mt : ℕ,∀ C' : ℝ,∀ m' : ℕ,
      ∃ Cl c : ℝ,0<Cl ∧ 0<c ∧ ∃ ml N₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf → E.T=T→∀ N≥N₀,2≤N→
      ∀ Kt : Pos→Pos,IsSmoothed Bs (E.K N) (scRho N) Kt→
        Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r→
          ∃ S : ℕ→Finset (Fin N),
            (∀ j<nSteps (innerLen T N) te,(R.inner E Z te j).IsList Z (C*logScale N^m) m₁ (S j)) ∧
            ∀ S' : ℕ→Finset (Fin N),
              (∀ j<nSteps (innerLen T N) te,S' j⊆S j ∧ (R.inner E Z te j).IsList Z (C'*logScale N^m') m₁ (S' j)) →
                ∀ g : ℕ,Nonempty (FrameFineRestartData R E Kt Z te S' g (Cl*logScale N^ml) c)

end ChaosF.Proofs
