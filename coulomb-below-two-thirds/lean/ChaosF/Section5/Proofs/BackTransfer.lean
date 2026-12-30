module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.BackTransferLinear

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical CoulombCutoff RepulsiveChaos ChaosF.S5 Filter Topology

/-- Exact identity between the backward end-impulse representation and
the step impulse, because the backward end array is the actual array. -/
theorem back_end_imp {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (hb : I.b∈paddedWindow E.T pad)
    (Z : ℝ→Config N) (i k : Fin N) :
    endImp I E true (fin I E Z true i) (fin I E Z true k)=I.imp E Z true i k := by
  have he (j : Fin N) : fin I E Z true j=Z I.b j := hE.flow.self _ hb _
  simp only [he,endImp,Step.imp,Step.ref,Step.from',Step.to',if_true,Env.bar]

set_option maxHeartbeats 650000 in
/-- Taylor transfer of the backward deviation with the derivative at
the inverse image of the actual final mark. The inverse Lipschitz
estimate pays for the Taylor error in terms of the forward deviation. -/
theorem back_transfer_point {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ha : I.a∈paddedWindow E.T pad) (hb : I.b∈paddedWindow E.T pad)
    (hh : 0<I.h) {G : Phase→Phase} (hG : ContDiff ℝ 2 G)
    (he : G=fun z=>backScaleL I.h⁻¹ (E.φ I.b I.a (backScaleL I.h z)))
    {B D : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hG₁ : ∀ x,‖fderiv ℝ G x‖≤B)
    (hG₂ : ∀ x,‖iteratedFDeriv ℝ 2 G x‖≤D*I.h^3)
    (hLip : ∀ x y,‖G x-G y‖≤B*‖x-y‖ ∧ ‖x-y‖≤B*‖G x-G y‖)
    (Z : ℝ→Config N) (i : Fin N) :
    fin I E Z true i=fin I E Z false i+bracket I.h (I.dev E Z false I.b i) ∧
    ‖I.dev E Z false I.b i-∑ k∈Finset.univ.erase i,
      coefA I E true (recvBack I E) (fin I E Z true) i k‖ ≤
      B*I.err E Z true i+(D*B^2)*I.h^3*‖I.dev E Z false I.b i‖^2 ∧
    ‖I.dev E Z false I.b i‖≤B*‖I.dev E Z true I.a i‖ := by
  let U := backScaleL I.h
  let V := backScaleL I.h⁻¹
  have hUi (x : Phase) : U (V x)=x := by
    change (I.h • (I.h⁻¹ • x.1),x.2)=x
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  have hVi (x : Phase) : V (U x)=x := back_scale_inv hh.ne' x
  let z := Z I.b i
  let x := V (Z I.a i)
  let y := V (E.φ I.a I.b z)
  let ep := I.dev E Z false I.b i
  let en := I.dev E Z true I.a i
  have hfin (j : Fin N) : fin I E Z true j=Z I.b j := hE.flow.self _ hb _
  have hfp : ep=V (z-fin I E Z false i) := rfl
  have hfn : en=x-y := by
    change V (Z I.a i-E.φ I.a I.b z)=_
    exact map_sub V _ _
  have hGx : G x=V (fin I E Z false i) := by
    rw [he]
    change V (E.φ I.b I.a (U x))=_
    rw [show U x=Z I.a i from hUi _]
    rfl
  have hGy : G y=V z := by
    rw [he]
    change V (E.φ I.b I.a (U y))=_
    rw [show U y=E.φ I.a I.b z from hUi _,hE.flow.comp _ hb _ ha _ hb,hE.flow.self _ hb]
  have hep : ep=G y-G x := by rw [hGx,hGy,hfp,map_sub]
  have hforward : ‖ep‖≤B*‖en‖ := by
    rw [hep,hfn,norm_sub_rev (G y) (G x)]
    exact (hLip x y).1
  have hbackward : ‖en‖≤B*‖ep‖ := by
    rw [hep,hfn,norm_sub_rev (G y) (G x)]
    exact (hLip x y).2
  let L : Phase→L[ℝ] Phase := -fderiv ℝ G y
  have hL (s : Phase) : recvBack I E z s=L s := back_recv_deriv_identity I E hh.ne' hG he z s
  have hLn : ‖L‖≤B := by simpa [L] using hG₁ y
  have hTaylor := back_taylor hG (show 0≤D*I.h^3 by positivity) hG₂ y x
  have hErr : ‖ep-L en‖≤(D*B^2)*I.h^3*‖ep‖^2 := by
    have hEq : ep-L en=-(G x-G y-fderiv ℝ G y (x-y)) := by
      rw [hep,hfn]
      change G y-G x-(-(fderiv ℝ G y (x-y)))=_
      abel
    rw [hEq,norm_neg]
    have hn : ‖x-y‖≤B*‖ep‖ := hfn ▸ hbackward
    calc _ ≤ D*I.h^3*‖x-y‖^2 := hTaylor
      _ ≤ D*I.h^3*(B*‖ep‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity)
      _ = _ := by ring
  have hsum : ∑ k∈Finset.univ.erase i,coefA I E true (recvBack I E) (fin I E Z true) i k =
      L (∑ k∈Finset.univ.erase i,I.imp E Z true i k) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [coefA,if_neg (Finset.mem_erase.mp hk).1,back_end_imp I E hE hb Z i k,hfin i]
    exact hL _
  refine ⟨?_,?_,hforward⟩
  · rw [hfin i]
    change z=fin I E Z false i+U ep
    rw [hfp,hUi]
    abel
  · rw [hsum]
    let W := ∑ k∈Finset.univ.erase i,I.imp E Z true i k
    change ‖ep-L W‖≤_
    have hE' : I.err E Z true i=‖en-W‖ := rfl
    have htail : ‖L (en-W)‖≤B*I.err E Z true i :=
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))).trans_eq (by rw [hE'])
    have heq : ep-L W=(ep-L en)+L (en-W) := by rw [map_sub]; abel
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add hErr htail).trans_eq (by ring))

/-- Frozen backward_transfer node. -/
theorem backward_transfer_proof (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → IsRecv C (recvBack I E) ∧
      ∀ Z : ℝ → Config N, (∀ i, fin I E Z true i = fin I E Z false i + bracket I.h (I.dev E Z false I.b i)) ∧
        ∀ i, ‖I.dev E Z false I.b i - ∑ k ∈ Finset.univ.erase i, coefA I E true (recvBack I E) (fin I E Z true) i k‖ ≤ C * (I.err E Z true i + I.h ^ 3 * ‖I.dev E Z false I.b i‖ ^ 2) ∧
          ‖I.dev E Z false I.b i‖ ≤ C * ‖I.dev E Z true I.a i‖ := by
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩
  let B := Real.exp (1+Cf)
  let D := Cf*Real.exp (3*(1+Cf))
  let C := B+D*B^2+1
  have hB : 0<B := Real.exp_pos _
  have hD : 0≤D := by dsimp [D]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hBC : B≤C := by dsimp [C]; nlinarith [mul_nonneg hD (sq_nonneg B)]
  have hDC : D*B^2≤C := by dsimp [C]; linarith
  have hhpos : 0<(260880:ℝ)*eta := by norm_num [eta]
  have hlim := (tendsto_rpow_neg_atTop hhpos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he : ∀ᶠ N : ℕ in atTop,scH N≤pad/2 := by
    simpa [powScale,scH,Function.comp_def,neg_mul] using hlim.eventually (eventually_le_nhds (show 0<pad/2 by positivity))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp he
  refine ⟨C,hC,N₀,?_⟩
  intro E hE hET N hNN hN I hI ht
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<(N:ℝ) := by linarith
  have hh : 0<I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos hn0 _
  have hh1 : I.h≤1 := by rw [hI.1]; exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hhpad : I.h≤pad/2 := by rw [hI.1]; exact hN₀ N hNN
  have ha : I.a∈Icc 0 E.T := ⟨ht.start,ht.order.trans (hET.symm ▸ ht.stop)⟩
  have hb : I.b∈Icc 0 E.T := ⟨ht.start.trans ht.order,hET.symm ▸ ht.stop⟩
  let G := fun x=>backScaleL I.h⁻¹ (E.φ I.b I.a (backScaleL I.h x))
  obtain ⟨hG,hG₁,hG₂,hLip⟩ := back_scaled_reference hE.data hE.flow ha ht.order ht.length hh hh1 hhpad
  have ha' := dns_stop_padded hE.data.toDensData ha
  have hb' := dns_stop_padded hE.data.toDensData hb
  have hrecv := back_recv_valid I E hE ha' hb' hh.ne' (G:=G) hG rfl hG₁
  refine ⟨⟨hrecv.meas,hrecv.linear,fun z s=>(hrecv.bound z s).trans (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))⟩,?_⟩
  intro Z
  have hpoint (i : Fin N) := back_transfer_point I E hE ha' hb' hh (G:=G) hG rfl
    hB.le hD hG₁ hG₂ hLip Z i
  refine ⟨fun i=>(hpoint i).1,fun i=>⟨?_,?_⟩⟩
  · refine (hpoint i).2.1.trans ?_
    have hE0 : 0≤I.err E Z true i := norm_nonneg _
    have hX0 : 0≤I.h^3*‖I.dev E Z false I.b i‖^2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hBC hE0,
      mul_le_mul_of_nonneg_right hDC hX0]
  · exact (hpoint i).2.2.trans (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))

end ChaosF.Proofs
