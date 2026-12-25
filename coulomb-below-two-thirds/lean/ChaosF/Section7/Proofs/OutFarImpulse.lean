module

public import ChaosF.Section7.Proofs.OutImpFixed
public import ChaosF.Section7.Proofs.OutImpModulus
public import ChaosF.Section7.Proofs.OutFarMesh
public import ChaosF.Section7.Proofs.OutLongInputs

/-! # The far reference impulse on an outer step -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S7 Classical

theorem out_far_impulse_test : out_Input_far_impulse_test := by
  intro χ hχ T pad Cf cf a Cl ha ml
  obtain ⟨C,hC,m,n₁,hfixed⟩ := out_imp_fixed χ hχ T pad Cf cf (a+1) Cl (by linarith) ml
  obtain ⟨n₂,hmesh⟩ := out_mesh_good a 12
  refine ⟨C+(16+|Cf|),by positivity,m,n₁+n₂,?_⟩
  intro E hE hET N hn hN I hh hd ht b
  subst T
  have hCf := hE.data.C_pos
  obtain ⟨hD,_,hDh,hh1,_,_⟩ := out_imp_scales hN hh
  have hh₀ := hD.trans_le hDh
  have hn2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨S,hcard,hmem,hcover⟩ := out_mesh_cover hN ht.order
  have hS : (S.card : ℝ) ≤ (N:ℝ)^12 := by
    refine hcard.trans ?_
    rw [show (12:ℕ)=2+10 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ht.length,hh1,hn2]) (by positivity)
  let μ := productLaw E.f (I.from' b) N
  choose! G hG hgood using fun s hs =>
    hfixed E hE rfl N (by omega) hN I hh hd ht b s (hmem s hs)
  obtain ⟨H,hH,hall⟩ := hmesh N (by omega) S hS μ (fun _ => μ) (fun _ => id) G
    (fun _ _ => MeasurePreserving.id μ) hG
  refine ⟨H,hH,?_⟩
  intro Z hZ A hA i hi hiso t ht'
  have hgrid (s) (hs : s ∈ S) := hgood s hs Z (hall Z hZ s hs) A hA i hi hiso
  have h := out_mesh_interpolate (by positivity : 0 ≤ (16+Cf)*(N:ℝ)^2)
    S (fun v => farImp E I χ (scD N) b Z v i) hmem hcover
    (out_imp_modulus hN I E hE ht hh χ hχ b Z i) hgrid t ht'
  rw [abs_of_pos hCf,add_mul,add_mul]
  refine h.trans (add_le_add le_rfl ((out_imp_mesh_error hN hh (by positivity)).trans ?_))
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (mid_logScale_one_le N hN))) (by positivity)

end ChaosF.Proofs
