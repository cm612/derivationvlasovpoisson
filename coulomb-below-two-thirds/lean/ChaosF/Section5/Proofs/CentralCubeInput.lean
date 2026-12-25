module
public import ChaosF.Section5.MidDefs

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset

/-- Only the first two (nonnegative) conclusions of the already frozen
linear_positive_test; fixing C'=1,m'=0 and projecting them gives this
input, which is discharged when that existing node is proved. -/
def CentralCubePositiveInput (Bs : ℕ→ℝ) (T pad Cf cf a A CM : ℝ) : Prop :=
    ∃ C : ℝ,0<C ∧ ∃ m : ℕ,∃ c : ℝ,0<c ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ I : Step N,I.Inner→I.InTime T→∀ back,
      ∀ M : Phase→Phase→Phase,IsRecv CM M→∀ Q : Piece,Q.Ok N Bs→∀ g : Phase→Phase×ℝ,IsClip Q.ell (tStar N) g→
        ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w∈G,let ci := coefC g (coefA I E back M w)
          ∃ D : Finset (Fin N),(D.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
            (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,Q.U N*Q.I E N A I.b (w i) (w j)*F0 (‖ci i‖/Q.ell)≤
              C*logScale N^m*(scH N*scTau N^3*Q.r/Q.ar N^2)+(N:ℝ)^(-c)*(likelihoodScale N*scH N)) ∧
            (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,Q.U N/Q.ell*Q.I E N A I.b (w i) (w j)*min Q.ell ‖coefA I E back M w i j‖≤
              (N:ℝ)^(-c)*(likelihoodScale N*scH N))

end ChaosF.Proofs
