module
public import ChaosF.Section5.Proofs.CentralTrapScale
public import ChaosF.Section5.Proofs.CentralTrapSecant
public import ChaosF.Section5.Proofs.CentralTrapPairError
public import ChaosF.Section5.Proofs.CentralPairPrice

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_trap_actual {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (F : Phase×Phase→ℝ) (hF : ContDiff ℝ 3 F) (a : Fin N→Fin N→Phase)
    (e : Fin N→Phase) (R : Fin N→ℝ) {ell tc W Λ : ℝ} (hell : 0<ell)
    (hW : 0≤W) (hΛ : 1≤Λ)
    (h3 : ∀ x,‖x‖≤2*ell→‖iteratedFDeriv ℝ 3 F x‖≤W/ell^3)
    (i j : Fin N) (hJi : ((edges a tc i).card:ℝ)≤Λ) (hJj : ((edges a tc j).card:ℝ)≤Λ)
    (hei : ‖e i-∑ k∈univ.erase i,a i k‖≤R i) (hej : ‖e j-∑ k∈univ.erase j,a j k‖≤R j) :
    |trap χ ell F (e i) (e j)-(∑ k∈edges a tc i,trap χ ell F (a i k) 0)-
      (∑ k∈edges a tc j,trap χ ell F 0 (a j k))|≤
      2*(16*C+8)*W*(2*Λ+1)^3*(centralGoodPrice a ell tc R i j+centralGoodPrice a ell tc R j i) := by
  let G := fun x : Phase×Phase=>F (ell • x)
  let T := centralNormTrap χ G
  let K := (16*C+8)*W
  have hC0 : 0≤C := zero_le_one.trans hC.Cpos
  have hK : 0≤K := by unfold K; positivity
  obtain ⟨hG,hG3⟩ := central_trap_scale F hF hell hW h3
  change ContDiff ℝ 3 G at hG
  change ∀ x,‖x‖≤2→‖iteratedFDeriv ℝ 3 G x‖≤W at hG3
  have hval (x : Phase×Phase) : |T x|≤K*(centralCapNorm x)^3 :=
    (central_norm_trap_cubic hχ hC G hG hW hG3 x).trans (mul_le_mul_of_nonneg_right
      (by unfold K; nlinarith [mul_nonneg hC0 hW]) (by positivity [central_cap_nonneg x]))
  have hsec (x y : Phase×Phase) : |T x-T y|≤K*(max (centralCapNorm x) (centralCapNorm y))^2*centralCapNorm (x-y) :=
    central_norm_trap_secant hχ hC G hG hW hG3 x y
  let b := fun l=>ell⁻¹ • (coefC (clipPsi tc) a l).1
  let a' := fun l k=>ell⁻¹ • a l k
  let e' := fun l=>ell⁻¹ • e l
  have hb (l : Fin N) : centralCapNorm (b l)=centralRowG a ell tc l := by
    unfold centralCapNorm b centralRowG rowU
    rw [central_normal_norm hell,central_row_sum_norm]
  have hErr (l : Fin N) (hl : ‖e l-∑ k∈univ.erase l,a l k‖≤R l) :
      ‖e' l-(b l+∑ k∈edges a tc l,a' l k)‖≤R l/ell := by
    unfold e' b a'
    rw [←smul_sum,←smul_add,central_row_split,←smul_sub,central_normal_norm hell]
    exact div_le_div_of_nonneg_right hl hell.le
  have h := central_trap_pair_error T K hK hval hsec (edges a tc i) (edges a tc j)
    (a' i) (a' j) (b i) (b j) (e' i) (e' j) Λ (R i/ell) (R j/ell) hΛ hJi hJj (hErr i hei) (hErr j hej)
  obtain ⟨hDi,hZi,hBi⟩ := central_row_cap_sum a hell i (tc:=tc)
  obtain ⟨hDj,hZj,hBj⟩ := central_row_cap_sum a hell j (tc:=tc)
  dsimp only at h
  have hinst : (fun a b : Fin N=>Classical.propDecidable (a=b))=(inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  rw [hinst,hb,hb,hDi,hDj,hZi,hZj,hBi,hBj] at h
  have htr (x y : Phase) : T (ell⁻¹ • x,ell⁻¹ • y)=trap χ ell F x y := by
    rw [central_trap_normal_eq χ F hF hell x y]
    exact central_norm_trap_eq χ G _
  have hti (k : Fin N) : T (a' i k,0)=trap χ ell F (a i k) 0 := by
    simpa only [smul_zero] using htr (a i k) 0
  have htj (k : Fin N) : T (0,a' j k)=trap χ ell F 0 (a j k) := by
    simpa only [smul_zero] using htr 0 (a j k)
  rw [show T (e' i,e' j)=trap χ ell F (e i) (e j) from htr _ _] at h
  simp_rw [hti,htj] at h
  apply h.trans
  have hgi := central_rowG_cubic a hell i (tc:=tc)
  have hgj := central_rowG_cubic a hell j (tc:=tc)
  unfold centralGoodPrice centralRowH K
  have hh : min 1 (R i/ell)+min 1 (R j/ell)+(centralRowG a ell tc i)^3+(centralRowG a ell tc j)^3+
    (centralRowG a ell tc i+centralRowG a ell tc j)*(rowD a ell tc i+rowD a ell tc j)+
    rowB a ell tc i+rowB a ell tc j+rowD a ell tc i*rowZ a ell tc j+rowD a ell tc j*rowZ a ell tc i ≤
    min 1 (R i/ell)+F1 (rowU a ell tc i)+
      rowD a ell tc i*(centralRowG a ell tc i+centralRowG a ell tc j+rowZ a ell tc j)+rowB a ell tc i+
    (min 1 (R j/ell)+F1 (rowU a ell tc j)+
      rowD a ell tc j*(centralRowG a ell tc j+centralRowG a ell tc i+rowZ a ell tc i)+rowB a ell tc j) := by nlinarith only [hgi,hgj]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0≤2*((16*C+8)*W)*(2*Λ+1)^3)).trans_eq (by ring)

end ChaosF.Proofs
