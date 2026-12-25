module
public import ChaosF.Section5.Proofs.CentralPiecePair

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_piece_pair_finish {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C B CD : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C) (hB : 0≤B) (hCD : CD≤B)
    {Q : Piece} {E : Env} {A t Λ : ℝ} (hell : 0<Q.ell) (htc : Q.tc N≤Q.ell) (hΛ : 1≤Λ)
    (hW : ∀ x y,0≤Q.U N*Q.I E N A t x y)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y) ∧ ∀ n≤3,∀ s : Phase×Phase,‖s‖≤2*Q.ell→
      ‖iteratedFDeriv ℝ n (Q.F E N t x y) s‖≤CD*(Q.U N*(Q.ell^n)⁻¹*Q.I E N A t x y))
    (hP : ∀ x y : Phase,Q.P E N t x y=Q.P E N t y x)
    (y z : Config N) (ay az : Fin N→Fin N→Phase) (e : Fin N→Phase) (ey ez : Fin N→ℝ)
    (𝒜y 𝒜z : Finset (Fin N)) (i j : Fin N)
    (hyJi : ((edges ay (Q.tc N) i).card:ℝ)≤Λ) (hyJj : ((edges ay (Q.tc N) j).card:ℝ)≤Λ)
    (hzJi : ((edges az (Q.tc N) i).card:ℝ)≤Λ) (hzJj : ((edges az (Q.tc N) j).card:ℝ)≤Λ)
    (hyi : ‖e i-∑ k∈univ.erase i,ay i k‖≤ey i) (hyj : ‖e j-∑ k∈univ.erase j,ay j k‖≤ey j)
    (hzi : ‖e i-∑ k∈univ.erase i,az i k‖≤ez i) (hzj : ‖e j-∑ k∈univ.erase j,az j k‖≤ez j)
    (hshift : ∀ l,z l=y l+bracket (scH N) (e l)) :
    let g := fun i j=>centralDirected χ Q E t (-1) y ay i j+centralDirected χ Q E t 1 z az i j+
      centralDefectDirected χ Q E t y ay i j
    let M := fun i j=>Q.U N*Q.I E N A t (y i) (y j)*centralEndPrice χ ay Q.ell (Q.tc N) ey 𝒜y i j
    let R := fun i j=>Q.U N*Q.I E N A t (z i) (z j)*centralEndPrice χ az Q.ell (Q.tc N) ez 𝒜z i j
    |Q.P E N t (z i) (z j)-Q.P E N t (y i) (y j)-g i j-g j i|≤
      8300*C*B*Λ^4*(M i j+R i j) := by
  intro g M R
  let Y := centralEndpointTerm (-1) (Q.P E N t (y i) (y j)) (theta χ Q.ell (e i)) (theta χ Q.ell (e j))
    (Q.G E N t (y i) (y j) (clipPhi χ Q.ell (e i)).1) (Q.G E N t (y j) (y i) (clipPhi χ Q.ell (e j)).1)
  let Z := centralEndpointTerm 1 (Q.P E N t (z i) (z j)) (theta χ Q.ell (e i)) (theta χ Q.ell (e j))
    (Q.G E N t (z i) (z j) (clipPhi χ Q.ell (e i)).1) (Q.G E N t (z j) (z i) (clipPhi χ Q.ell (e j)).1)
  let D := trap χ Q.ell (Q.F E N t (y i) (y j)) (e i) (e j)
  have hid : Q.P E N t (z i) (z j)-Q.P E N t (y i) (y j)=Y+Z+D := by
    unfold Y Z D
    rw [hshift i,hshift j]
    exact central_piece_endpoint_identity hP (fun x y=>(hF x y).1) χ Q.ell (y i) (y j) (e i) (e j)
  have hY := central_piece_endpoint_bound hχ hC hB hCD hell htc hΛ hW hF hP y ay e ey 𝒜y i j hyJi hyJj hyi hyj (-1) (by norm_num)
  have hZ := central_piece_endpoint_bound hχ hC hB hCD hell htc hΛ hW hF hP z az e ez 𝒜z i j hzJi hzJj hzi hzj 1 (by norm_num)
  have hD := central_piece_defect_bound hχ hC hB hCD hell hΛ hW hF hP y ay e ey 𝒜y i j hyJi hyJj hyi hyj
  let fY := Y-centralDirected χ Q E t (-1) y ay i j-centralDirected χ Q E t (-1) y ay j i
  let fZ := Z-centralDirected χ Q E t 1 z az i j-centralDirected χ Q E t 1 z az j i
  let fD := D-centralDefectDirected χ Q E t y ay i j-centralDefectDirected χ Q E t y ay j i
  have hY' : |fY|≤7000*C*B*Λ^4*M i j := hY.trans_eq (by unfold M; ring)
  have hZ' : |fZ|≤7000*C*B*Λ^4*R i j := hZ.trans_eq (by unfold R; ring)
  have hD' : |fD|≤1300*C*B*Λ^4*M i j := hD.trans_eq (by unfold M; ring)
  rw [hid,show Y+Z+D-g i j-g j i=fY+fZ+fD by unfold g fY fZ fD; ring]
  have hR : 0≤R i j := mul_nonneg (hW _ _) (central_end_price_nonneg χ az hell ez 𝒜z i j ((norm_nonneg _).trans hzi) ((norm_nonneg _).trans hzj))
  have hC0 : 0≤C := zero_le_one.trans hC.Cpos
  nlinarith only [abs_add_le fY fZ,abs_add_le (fY+fZ) fD,hY',hZ',hD',show 0≤C*B*Λ^4*R i j by positivity]

end ChaosF.Proofs
