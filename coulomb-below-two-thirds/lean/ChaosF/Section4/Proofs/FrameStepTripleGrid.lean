module
public import ChaosF.Section4.Proofs.FrameStepInputs
public import ChaosF.Section4.Proofs.FrameStepKernel
public import ChaosF.Section4.Proofs.ContactCanonicalGrid
public import ChaosF.Section4.Proofs.PairInnerScales

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory Classical
set_option backward.isDefEq.respectTransparency false

/-- A reference-only triple test, on marks at either step endpoint. -/
def FrameStepTripleCert {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool)
    (Z : Config N) (Λ C' : ℝ) (m' : ℕ) (c : ℝ) : Prop :=
  ∃ D : Finset (Fin N),(D.card:ℝ)≤Λ*likelihoodScale N ∧
    ∀ S⊆Dᶜ,(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N →
      |I.tripleSum E χ (nearK E χ N) (E.ε N*powScale (-10350) N) (Step.dFlat N)
        back (fun _ _=>1) Z S|≤(N:ℝ)^(-c)*(likelihoodScale N*scH N)

theorem frame_step_triple_geom {N : ℕ} (I I' : Step N)
    (ha : I.a=I'.a) (hb : I.b=I'.b) (hh : I.h=I'.h) (hd : I.d=I'.d)
    (E : Env) (χ : ℝ → ℝ) (back : Bool) (Z : Config N) (Λ C' : ℝ) (m' : ℕ) (c : ℝ)
    (h : FrameStepTripleCert I' E χ back Z Λ C' m' c) :
    FrameStepTripleCert I E χ back Z Λ C' m' c := by
  cases I with
  | mk a b h d J P =>
    cases I' with
    | mk a' b' h' d' J' P' =>
      dsimp only at ha hb hh hd
      subst a'; subst b'; subst h'; subst d'
      exact h

theorem frame_step_triple_grid (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ)
    (hCf : 0<Cf) (ha : 0<a) (hTriple : FrameTripleTestInput) :
    ∃ C : ℝ,0<C ∧ ∃ m : ℕ,∀ C' : ℝ,∀ m' : ℕ,∃ c : ℝ,0<c ∧ ∃ n₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥n₀,2≤N→
      Tested (N:=N) E a 16 (fun Z te=>∀ j<nSteps (innerLen T N) te,∀ back : Bool,
        FrameStepTripleCert (fdiffCanon T N te j) E χ back
          (Z ((fdiffCanon T N te j).from' back)) (C*logScale N^m) C' m' c) := by
  obtain ⟨CK,hCK,hK⟩ := frame_step_kernel hχ Cf hCf.le
  obtain ⟨C,hC,m,hTest⟩ := hTriple χ hχ T pad Cf cf (a+1) CK (by linarith)
  refine ⟨C,hC,m,?_⟩
  intro C' m'
  obtain ⟨c,hc,n₁,h₁⟩ := hTest C' m'
  obtain ⟨n₂,h₂⟩ := pair_inner_scales Cf hCf
  obtain ⟨n₃,hgrid⟩ := contact_canonical_grid T pad Cf cf a ha
    (fun N E I back Z=>FrameStepTripleCert I E χ back Z (C*logScale N^m) C' m' c)
    (max n₁ n₂) (by
      intro E hE hET N hN hN2 I hI ht back
      have hsmall := (h₂ N (by omega) hN2 E.β hE.beta).2.2.2.2.2.1
      obtain ⟨hr,hs,hcut,hderiv⟩ := hK N E pad cf hE hN2 hsmall
      exact h₁ E hE hET N (by omega) hN2 I hI ht back (nearK E χ N) hr hs hcut hderiv
        (fun _ _=>1) measurable_const (fun _ _=>rfl) (fun _ _=>by norm_num))
  exact ⟨c,hc,n₃,hgrid⟩
end ChaosF.Proofs
