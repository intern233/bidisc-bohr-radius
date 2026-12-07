import SchurWordSound
open Finset Matrix BidiscBohr.Certificate.KernelMatrix
set_option maxRecDepth 12000
noncomputable section
namespace BidiscBohr.SchurCert.Whole

def ones : A (n:=n) := fun _ _ => 1
theorem ones_bound : bounded ones 1 := by intro i j; simp [ones]
theorem identity_bound : bounded (1 : A (n:=n)) 1 := by
  intro i j; by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem grid_diag : gridEval (x:ℤ) y (1 : A (n:=n))=theDiagonal := by
  change (∑ i : Fin n,(x:ℤ)^i.val * ∑ j : Fin n, (y:ℤ)^j.val * (if i=j then 1 else 0))=_
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,←mul_pow]
  have hxy : (x:ℤ)*(y:ℤ)=(2:ℤ)^(gap+width) := by simp only [x,y,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  rw [hxy,← geo_eq_axisEval_one]
  change _=Int.ofNat (repunit2 (gap+width) n)
  simp only [repunit2_spec (show 0<gap+width by decide),Int.ofNat_eq_natCast,natGeo_int,
    Nat.cast_pow,Nat.cast_ofNat]

theorem grid_ones : gridEval (x:ℤ) y ones=unitGrid := by
  change (∑ i : Fin n,(x:ℤ)^i.val * ∑ j : Fin n, (y:ℤ)^j.val * 1)=_
  simp only [mul_one,←Finset.sum_mul,←geo_eq_axisEval_one,unitGrid,lowRep,highRep]
  ring

theorem eval_prod {a b : Word} (ha : WordSpec a) (hb : WordSpec b) :
    gridEval (x:ℤ) y (mat a*mat b)=product a b := by
  rw [grid_mul]
  simp only [ha.asCol,hb.asRow,product,isum_eq_fin]

theorem eval_trans {a : Word} (h : WordSpec a) :
    gridEval (x:ℤ) y (mat a).transpose=transposeEval a := by
  change (∑ k : Fin n,(x:ℤ)^k.val * axisEval (y:ℤ) (fun j => mat a j k))=_
  simp only [h.lowCol,transposeEval,isum_eq_fin,bits_eq,pow_mul,Nat.cast_pow,Nat.cast_ofNat,x]

theorem solve_sound {a p e : Word} (ha : WordSpec a) (hp : WordSpec p) (he : WordSpec e)
    (hz : solveCheck a p e=true) (hs : 66*(a.offset:ℤ)*p.offset+(2^232+e.offset)<(y:ℤ)) :
    mat a*mat p=(2^232:ℤ) • (1 : A (n:=n))+mat e := by
  have hi : bounded ((2^232:ℤ) • (1 : A (n:=n))) (2^232) := by
    convert bound_smul ((2:ℤ)^232) identity_bound using 1 <;> norm_num
  apply eq_of_eval x y (by exact_mod_cast y_pos) (by exact_mod_cast xy_le)
    (bound_mul (Nat.cast_nonneg a.offset) ha.bound hp.bound) (bound_add hi he.bound) hs
  rw [eval_prod ha hp,grid_add,grid_smul,grid_diag,he.asGrid]
  exact of_decide_eq_true hz

structure Specs (m : Mode) : Prop where
  a : WordSpec m.a
  b : WordSpec m.b
  c : WordSpec m.c
  ct : WordSpec m.ct
  xp : WordSpec m.xp
  xq : WordSpec m.xq
  rp : WordSpec m.rp
  rq : WordSpec m.rq
  yp : WordSpec m.yp
  yq : WordSpec m.yq
  quad : WordSpec m.quad
  mid : WordSpec m.mid
  loss : WordSpec m.loss
  complement : WordSpec m.complement

structure MatrixFacts (m : Mode) (d : ℕ) : Prop where
  xp : bounded (mat m.xp) (2^229)
  xq : bounded (mat m.xq) (2^229)
  c : bounded (mat m.c) (2^50)
  rp : bounded (mat m.rp) (2^56)
  rq : bounded (mat m.rq) (2^56)
  solveP : mat m.a*mat m.xp=(2^232:ℤ) • (1 : A (n:=n))+mat m.rp
  solveQ : mat m.b*mat m.xq=(2^232:ℤ) • (1 : A (n:=n))+mat m.rq
  quad : mat m.quad=mat m.c*(mat m.xq*(mat m.c).transpose)+(mat m.c).transpose*(mat m.xp*mat m.c)
  rounding : ∀ i j,2*|roundDen d*mat m.mid i j-
    (roundCoeff d*(mat m.a i j+mat m.b i j)+roundCoefU d*mat m.quad i j)*2^76| ≤ roundDen d

theorem mode_sound (m : Mode) (d : ℕ) (S : Specs m)
    (p : solveCheck m.a m.xp m.rp=true) (q : solveCheck m.b m.xq m.rq=true)
    (g : quadCheck m=true) (r : roundCheck m d=true) (l : limitOK m d=true) : MatrixFacts m d := by
  simp only [quadCheck,roundCheck,limitOK,decide_eq_true_eq] at g r l
  obtain ⟨ltP,ltQ,ltC,ltRP,ltRQ,st,sP,sQ,sYP,sYQ,sG,sR,sL,denEven⟩ := l
  have wid : (bits width:ℤ)=(y:ℤ) := by rw [bits_eq]; rfl
  rw [wid] at st sP sQ sYP sYQ sG sR sL
  have hxy : (y:ℤ)^n≤(x:ℤ) := by exact_mod_cast xy_le
  have hy : 0<(y:ℤ) := by exact_mod_cast y_pos
  have t : (mat m.c).transpose=mat m.ct := by
    apply eq_of_eval x y hy hxy (a:=(mat m.c).transpose) (fun i j => S.c.bound j i) S.ct.bound st
    rw [eval_trans S.c,S.ct.asGrid]; exact g.1
  have yp : mat m.xp*mat m.c=mat m.yp := by
    apply eq_of_eval x y hy hxy (bound_mul (Nat.cast_nonneg m.xp.offset) S.xp.bound S.c.bound) S.yp.bound sYP
    rw [eval_prod S.xp S.c,S.yp.asGrid]; exact g.2.1
  have yq : mat m.xq*mat m.ct=mat m.yq := by
    apply eq_of_eval x y hy hxy (bound_mul (Nat.cast_nonneg m.xq.offset) S.xq.bound S.ct.bound) S.yq.bound sYQ
    rw [eval_prod S.xq S.ct,S.yq.asGrid]; exact g.2.2.1
  have hq : mat m.c*mat m.yq+mat m.ct*mat m.yp=mat m.quad := by
    apply eq_of_eval x y hy hxy (bound_add (bound_mul (Nat.cast_nonneg m.c.offset) S.c.bound S.yq.bound)
      (bound_mul (Nat.cast_nonneg m.ct.offset) S.ct.bound S.yp.bound)) S.quad.bound sG
    rw [grid_add,eval_prod S.c S.yq,eval_prod S.ct S.yp,S.quad.asGrid]; exact g.2.2.2
  refine ⟨fun i j => (S.xp.bound i j).trans ltP,fun i j => (S.xq.bound i j).trans ltQ,
    fun i j => (S.c.bound i j).trans ltC,fun i j => (S.rp.bound i j).trans ltRP,
    fun i j => (S.rq.bound i j).trans ltRQ,solve_sound S.a S.xp S.rp p sP,
    solve_sound S.b S.xq S.rq q sQ,by rw [t,yp,yq,hq],?_⟩
  let K := roundCoeff d • (mat m.a+mat m.b)+roundCoefU d • mat m.quad
  have hK : bounded K (roundCoeff d*(m.a.offset+m.b.offset)+roundCoefU d*m.quad.offset) := by
    have h₁ : 0≤roundCoeff d := by dsimp [roundCoeff]; positivity
    have h₂ : 0≤roundCoefU d := by dsimp [roundCoefU]; positivity
    simpa only [abs_of_nonneg h₁,abs_of_nonneg h₂] using
      bound_add (bound_smul (roundCoeff d) (bound_add S.a.bound S.b.bound)) (bound_smul (roundCoefU d) S.quad.bound)
  let scale := (2:ℤ)^76
  let c₁ := (m.loss.offset:ℤ)-roundDen d/2
  let c₂ := roundDen d-(m.loss.offset:ℤ)-m.complement.offset
  have e1 : roundDen d • mat m.mid + (-scale) • K = mat m.loss+c₁ • ones := by
    apply eq_of_eval x y hy hxy (bound_add (bound_smul _ S.mid.bound) (bound_smul _ hK))
      (bound_add S.loss.bound (bound_smul _ ones_bound))
    · simpa only [scale,c₁,abs_neg,abs_of_nonneg (by positivity : (0:ℤ)≤2^76),
        Int.natCast_natAbs,mul_one] using sR
    · simp only [K,grid_add,grid_smul,S.mid.asGrid,S.a.asGrid,S.b.asGrid,S.quad.asGrid,
        S.loss.asGrid,grid_ones,c₁,scale,neg_mul]
      simpa only [mul_comm _ ((2:ℤ)^76),sub_eq_add_neg] using r.1
  have e2 : mat m.loss+mat m.complement=c₂ • ones := by
    apply eq_of_eval x y hy hxy (bound_add S.loss.bound S.complement.bound) (bound_smul _ ones_bound)
    · simpa only [c₂,Int.natCast_natAbs,mul_one] using sL
    · rw [grid_add,grid_smul,S.loss.asGrid,S.complement.asGrid,grid_ones]; exact r.2
  intro i j
  have a1 := congrFun (congrFun e1 i) j
  have a2 := congrFun (congrFun e2 i) j
  simp only [K,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,ones,mul_one,scale,c₁,c₂,neg_mul] at a1 a2
  have p₁ := S.loss.unsigned i j
  have p₂ := S.complement.unsigned i j
  rw [mul_comm _ ((2:ℤ)^76)]
  rw [show (2:ℤ)*|roundDen d*mat m.mid i j-
    (2:ℤ)^76*(roundCoeff d*(mat m.a i j+mat m.b i j)+roundCoefU d*mat m.quad i j)| =
    |2*(roundDen d*mat m.mid i j-(2:ℤ)^76*(roundCoeff d*(mat m.a i j+mat m.b i j)+roundCoefU d*mat m.quad i j))| by
    rw [abs_mul]; norm_num]
  apply abs_le.mpr
  constructor <;> linarith only [a1,a2,p₁,p₂,denEven]

#print axioms mode_sound
end BidiscBohr.SchurCert.Whole
