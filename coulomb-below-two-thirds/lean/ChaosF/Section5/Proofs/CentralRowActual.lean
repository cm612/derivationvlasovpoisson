module
public import ChaosF.Section5.Proofs.CentralRowScale

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_row_cap_sum {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (i : Fin N) :
    (∑ k∈edges a tc i,(centralCapNorm (ell⁻¹ • a i k))^2)=rowD a ell tc i ∧
    (∑ k∈edges a tc i,centralCapNorm (ell⁻¹ • a i k))=rowZ a ell tc i ∧
    (∑ k∈edges a tc i,(centralCapNorm (ell⁻¹ • a i k))^2*
      (∑ l∈(edges a tc i).erase k,centralCapNorm (ell⁻¹ • a i l)))=rowB a ell tc i := by
  classical
  have hD (k : Fin N) : (centralCapNorm (ell⁻¹ • a i k))^2=edgeD a ell i k := by
    rw [central_normal_cap a hell,Real.sq_sqrt]
    unfold edgeD; positivity
  refine ⟨sum_congr rfl fun k _=>hD k,sum_congr rfl fun k _=>central_normal_cap a hell i k,?_⟩
  unfold rowB rowZ
  apply sum_congr rfl
  intro k hk
  rw [hD]
  congr 1
  simp_rw [central_normal_cap a hell]
  rw [←sum_erase_add _ _ hk]
  ring

theorem central_row_actual {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    {C : ℝ} (hC : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) C)
    (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (htc : tc≤ell)
    (i : Fin N) (e : Phase) (R Λ : ℝ) (hΛ : 1≤Λ) (hcard : ((edges a tc i).card:ℝ)≤Λ)
    (herr : ‖e-∑ k∈univ.erase i,a i k‖≤R) :
    let u := rowU a ell tc i
    let g := min 1 u
    let D := rowD a ell tc i
    let Z := rowZ a ell tc i
    let B := rowB a ell tc i
    let ρ := min 1 (R/ell)
    (|theta χ ell e-coefC (theta χ ell) a i|+
      ‖(clipPhi χ ell e).1-(coefC (clipPhi χ ell) a i).1‖/ell≤514*C*Λ^2*(ρ+F1 u+g*D+B)) ∧
    theta χ ell e≤1030*C*Λ^3*(D+F1 u+ρ) ∧
    ‖(clipPhi χ ell e).1‖/ell≤2*(Z+g+ρ) := by
  intro u g D Z B ρ
  let b := ell⁻¹ • (coefC (clipPsi tc) a i).1
  let e' := ell⁻¹ • e
  let a' := fun k=>ell⁻¹ • a i k
  have hb : ‖b‖=u := by unfold b u rowU; rw [central_normal_norm hell,central_row_sum_norm]
  have hb' : centralCapNorm b=g := by unfold centralCapNorm g; rw [hb]
  have he : ‖e'-(b+∑ k∈edges a tc i,a' k)‖≤R/ell := by
    unfold e' b a'
    rw [←smul_sum,←smul_add,central_row_split,←smul_sub,central_normal_norm hell]
    exact div_le_div_of_nonneg_right herr hell.le
  have hR : 0≤R/ell := div_nonneg ((norm_nonneg _).trans herr) hell.le
  have h := central_clip_at_error (theta χ 1) (fun x => (clipPhi χ 1 x).1) C hC
    (edges a tc i) a' b e' Λ (R/ell) hΛ hR hcard he
  obtain ⟨hD,hZ,hB⟩ := central_row_cap_sum a hell i (tc:=tc)
  dsimp only at h
  change (∑ k∈edges a tc i,(centralCapNorm (a' k))^2)=D at hD
  change (∑ k∈edges a tc i,centralCapNorm (a' k))=Z at hZ
  change (∑ k∈edges a tc i,(centralCapNorm (a' k))^2*(∑ l∈(edges a tc i).erase k,centralCapNorm (a' l)))=B at hB
  rw [hb,hb',hD,hZ] at h
  have hinst : (fun a b : Fin N=>Classical.propDecidable (a=b))=(inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  rw [hinst,hB] at h
  have hθ : theta χ 1 e'=theta χ ell e := by simp [e',theta]
  have hφ : (clipPhi χ 1 e').1=ell⁻¹ • (clipPhi χ ell e).1 := by simp [e',clipPhi,smul_comm ell⁻¹]
  rw [hθ,hφ,←central_row_theta_split hχ a hell htc i,←central_row_phi_split hχ a hell htc i] at h
  rw [←smul_sub,central_normal_norm hell,central_normal_norm hell] at h
  exact h

end ChaosF.Proofs
