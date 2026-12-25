module
public import ChaosF.Section5.Proofs.CentralPieceJets
public import ChaosF.Section5.Proofs.CentralEndpointActual
public import ChaosF.Section5.Proofs.CentralTrapEnd

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

noncomputable def centralDirected {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (E : Env) (t σ : ℝ)
    (w : Config N) (a : Fin N→Fin N→Phase) (i j : Fin N) : ℝ :=
  centralEndpointLinear σ (Q.P E N t (w i) (w j)) (coefC (theta χ Q.ell) a i)
    (Q.G E N t (w i) (w j) (coefC (clipPhi χ Q.ell) a i).1)

noncomputable def centralDefectDirected {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (E : Env) (t : ℝ)
    (w : Config N) (a : Fin N→Fin N→Phase) (i j : Fin N) : ℝ :=
  ∑ k∈edges a (Q.tc N) i,trap χ Q.ell (Q.F E N t (w i) (w j)) (a i k) 0

theorem central_piece_endpoint_bound {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C B CD : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C) (hB : 0≤B) (hCD : CD≤B)
    {Q : Piece} {E : Env} {A t Λ : ℝ} (hell : 0<Q.ell) (htc : Q.tc N≤Q.ell) (hΛ : 1≤Λ)
    (hW : ∀ x y,0≤Q.U N*Q.I E N A t x y)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y) ∧ ∀ n≤3,∀ s : Phase×Phase,‖s‖≤2*Q.ell→
      ‖iteratedFDeriv ℝ n (Q.F E N t x y) s‖≤CD*(Q.U N*(Q.ell^n)⁻¹*Q.I E N A t x y))
    (hP : ∀ x y : Phase,Q.P E N t x y=Q.P E N t y x)
    (w : Config N) (a : Fin N→Fin N→Phase) (e : Fin N→Phase) (R : Fin N→ℝ) (𝒜 : Finset (Fin N))
    (i j : Fin N) (hJi : ((edges a (Q.tc N) i).card:ℝ)≤Λ) (hJj : ((edges a (Q.tc N) j).card:ℝ)≤Λ)
    (hei : ‖e i-∑ k∈univ.erase i,a i k‖≤R i) (hej : ‖e j-∑ k∈univ.erase j,a j k‖≤R j)
    (σ : ℝ) (hσ : |σ|≤1) :
    |centralEndpointTerm σ (Q.P E N t (w i) (w j)) (theta χ Q.ell (e i)) (theta χ Q.ell (e j))
        (Q.G E N t (w i) (w j) (clipPhi χ Q.ell (e i)).1)
        (Q.G E N t (w j) (w i) (clipPhi χ Q.ell (e j)).1)-
      centralDirected χ Q E t σ w a i j-centralDirected χ Q E t σ w a j i|≤
      7000*C*Λ^4*(B*(Q.U N*Q.I E N A t (w i) (w j)))*centralEndPrice χ a Q.ell (Q.tc N) R 𝒜 i j := by
  obtain ⟨hp,hg,h₃⟩ := central_piece_jet_bound hCD hell hW hF (w i) (w j)
  obtain ⟨hp',hg',h₃'⟩ := central_piece_jet_bound hCD hell hW hF (w j) (w i)
  rw [central_piece_I_symm Q E N A t (w j) (w i)] at hg'
  unfold centralDirected
  rw [hP (w j) (w i)]
  exact central_endpoint_actual hχ hC a e R 𝒜 hell htc hΛ (mul_nonneg hB (hW _ _))
    i j hJi hJj hei hej σ _ hσ hp _ _ hg hg'

theorem central_piece_defect_bound {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C B CD : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C) (hB : 0≤B) (hCD : CD≤B)
    {Q : Piece} {E : Env} {A t Λ : ℝ} (hell : 0<Q.ell) (hΛ : 1≤Λ)
    (hW : ∀ x y,0≤Q.U N*Q.I E N A t x y)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y) ∧ ∀ n≤3,∀ s : Phase×Phase,‖s‖≤2*Q.ell→
      ‖iteratedFDeriv ℝ n (Q.F E N t x y) s‖≤CD*(Q.U N*(Q.ell^n)⁻¹*Q.I E N A t x y))
    (hP : ∀ x y : Phase,Q.P E N t x y=Q.P E N t y x)
    (w : Config N) (a : Fin N→Fin N→Phase) (e : Fin N→Phase) (R : Fin N→ℝ) (𝒜 : Finset (Fin N))
    (i j : Fin N) (hJi : ((edges a (Q.tc N) i).card:ℝ)≤Λ) (hJj : ((edges a (Q.tc N) j).card:ℝ)≤Λ)
    (hei : ‖e i-∑ k∈univ.erase i,a i k‖≤R i) (hej : ‖e j-∑ k∈univ.erase j,a j k‖≤R j) :
    |trap χ Q.ell (Q.F E N t (w i) (w j)) (e i) (e j)-
      centralDefectDirected χ Q E t w a i j-centralDefectDirected χ Q E t w a j i|≤
      1300*C*Λ^4*(B*(Q.U N*Q.I E N A t (w i) (w j)))*centralEndPrice χ a Q.ell (Q.tc N) R 𝒜 i j := by
  obtain ⟨hp,hg,h₃⟩ := central_piece_jet_bound hCD hell hW hF (w i) (w j)
  have h := central_trap_end hχ hC (Q.F E N t (w i) (w j)) (hF _ _).1 a e R 𝒜 hell
    (mul_nonneg hB (hW _ _)) hΛ h₃ i j hJi hJj hei hej
  have he (k : Fin N) : trap χ Q.ell (Q.F E N t (w i) (w j)) 0 (a j k)=
    trap χ Q.ell (Q.F E N t (w j) (w i)) (a j k) 0 :=
    central_piece_trap_swap hP (fun x y=>(hF x y).1) χ Q.ell (w i) (w j) 0 (a j k)
  simp_rw [he] at h
  exact h

end ChaosF.Proofs
