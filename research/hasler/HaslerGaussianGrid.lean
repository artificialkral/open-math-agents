import HaslerOrderInterface
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace HaslerGaussianGrid

abbrev Cell (h : ℕ) := Fin h × Fin h
abbrev R (k : ℕ) := ZMod (k^2+1)

def point (k a b : ℕ) : R k := ((1+a+k*b : ℕ):R k)
def small (k h : ℕ) (z : Cell h) : R k := point k z.1.val z.2.val

def weight (h a b : ℕ) : ℕ :=
  if b≤a then (if 1+a+b<h then 0 else 3) else (if a+b<h then 1 else 2)

theorem axis_sq (k : ℕ) : (k : R k)^2= -1 := by
  apply eq_neg_of_add_eq_zero_left
  let N := k^2+1
  have hn : ((k^2+1 : ℕ) : ZMod N)=0 := ZMod.natCast_self N
  push_cast at hn
  exact hn

theorem axis_four (k : ℕ) : (k:R k)^4=1 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,axis_sq];ring

private theorem point_bound {k a b : ℕ} (ha : a<k) (hb : b<k) : 1+a+k*b<k^2+1 := by
  have h := Nat.mul_le_mul_left k (show b+1≤k from hb)
  rw [Nat.mul_add_one] at h
  rw [pow_two]
  omega

private theorem point_inj {k a b c d : ℕ} (ha : a<k) (hb : b<k) (hc : c<k) (hd : d<k)
    (he : point k a b=point k c d) : a=c ∧ b=d := by
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have h := hm.eq_of_lt_of_lt (point_bound ha hb) (point_bound hc hd)
  have hh : a+k*b=c+k*d := by omega
  have hz := congrArg (fun v ↦ v%k) hh
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at hz
  have hbd : k*b=k*d := by omega
  exact ⟨hz,Nat.eq_of_mul_eq_mul_left (by omega) hbd⟩

private theorem rot {k a b : ℕ} (hb : b<k) :
    (k:R k)*point k a b=point k (k-1-b) a := by
  have he : k-1-b+b+1=k := by omega
  have hz := congrArg (fun n : ℕ ↦ (n:R k)) he
  simp only [point,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hz ⊢
  linear_combination (b:R k)*(axis_sq k)-hz

private theorem orient {k h : ℕ} (hk : k=2*h) (s : Cell h) :
    ∃ w : Cell h, (1+(k:R k))*small k h s=(k:R k)^(weight h s.1.val s.2.val)*small k h w := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := s
  change ∃ w : Cell h,(1+(k:R k))*point k a b=(k:R k)^(weight h a b)*small k h w
  by_cases hba : b≤a
  · let u := a-b
    let v := 1+a+b
    have hu : u<h := by dsimp [u];omega
    have hv : v<k := by dsimp [v];omega
    have he : (1+(k:R k))*point k a b=point k u v := by
      have he : u+b=a := Nat.sub_add_cancel hba
      have hh := congrArg (fun n : ℕ ↦ (n:R k)) he
      simp only [point,v,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at hh ⊢
      linear_combination (b:R k)*(axis_sq k)-hh
    by_cases hvh : v<h
    · exact ⟨(⟨u,hu⟩,⟨v,hvh⟩),by simpa [weight,hba,show 1+a+b<h from hvh,small] using he⟩
    · let c := k-1-v
      have hc : c<h := by dsimp [c];omega
      have hck : c<k := by omega
      have huk : u<k := by omega
      have hu' : k-1-u<k := by omega
      have hc' : k-1-c<k := by omega
      refine ⟨(⟨c,hc⟩,⟨u,hu⟩),?_⟩
      simp only [weight,if_pos hba,if_neg (show ¬1+a+b<h from hvh),small]
      rw [he,show (3:ℕ)=1+1+1 by decide,pow_succ' (k:R k),pow_succ' (k:R k),pow_one]
      rw [mul_assoc,mul_assoc,rot huk,rot hck,rot hu']
      have e1 : k-1-(k-1-u)=u := by omega
      have e2 : k-1-c=v := by dsimp [c];omega
      rw [e1,e2]
  · let u := k+a-b
    let v := a+b
    have hu : h≤u := by dsimp [u];omega
    have huk : u<k := by dsimp [u];omega
    have hv : v<k := by dsimp [v];omega
    have he : (1+(k:R k))*point k a b=point k u v := by
      have he : u+b=k+a := Nat.sub_add_cancel (by omega)
      have hh := congrArg (fun n : ℕ ↦ (n:R k)) he
      simp only [point,v,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at hh ⊢
      linear_combination (b:R k)*(axis_sq k)-hh
    let c := k-1-u
    have hc : c<h := by dsimp [c];omega
    have hck : c<k := by omega
    have ech : k-1-c=u := by dsimp [c];omega
    by_cases hvh : v<h
    · refine ⟨(⟨v,hvh⟩,⟨c,hc⟩),?_⟩
      simp only [weight,if_neg hba,if_pos (show a+b<h from hvh),small,pow_one]
      rw [he,rot hck,ech]
    · let d := k-1-v
      have hd : d<h := by dsimp [d];omega
      have hdk : d<k := by omega
      have edh : k-1-d=v := by dsimp [d];omega
      refine ⟨(⟨c,hc⟩,⟨d,hd⟩),?_⟩
      simp only [weight,if_neg hba,if_neg (show ¬a+b<h from hvh),small]
      rw [he,pow_two (k:R k),mul_assoc,rot hdk,rot hck,ech,edh]

private theorem unique_orbit {k h : ℕ} (hk : k=2*h) {s w : Cell h} (i : ℕ)
    (he : small k h s=(k:R k)^i*small k h w) : s=w := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := s
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := w
  change point k a b=(k:R k)^i*point k c d at he
  have hgi := pow_eq_pow_of_modEq (Nat.mod_modEq i 4) (axis_four k)
  rw [←hgi] at he
  have hh := Nat.mod_lt i (by decide : 0<4)
  generalize i%4=z at he hh
  have ha' : a<k := by omega
  have hb' : b<k := by omega
  have hc' : c<k := by omega
  have hd' : d<k := by omega
  have hdc : k-1-d<k := by omega
  have hcc : k-1-c<k := by omega
  interval_cases z
  · simp only [pow_zero,one_mul] at he
    obtain ⟨rfl,rfl⟩ := point_inj ha' hb' hc' hd' he
    rfl
  · rw [pow_one,rot hd'] at he
    have H := (point_inj ha' hb' hdc hc' he).1
    omega
  · rw [pow_two (k:R k),mul_assoc,rot hd',rot hc'] at he
    have H := (point_inj ha' hb' hcc hdc he).1
    omega
  · rw [show (3:ℕ)=1+1+1 by decide,pow_succ' (k:R k),pow_succ' (k:R k),pow_one,mul_assoc,mul_assoc,rot hd',rot hc',rot hdc] at he
    have H := (point_inj ha' hb' (by omega) hcc he).2
    omega

/-- Quartic Gauss lemma on the explicit square grid modulo k²+1. -/
theorem product {h k : ℕ} (hh : 0<h) (hk : k=2*h) (hq : (k^2+1).Prime) :
    (1+(k:R k))^(h*h)=(k:R k)^(∑ s : Cell h,weight h s.1.val s.2.val) := by
  classical
  let : Fact (k^2+1).Prime := ⟨hq⟩
  have hK : 1<k := by omega
  have hY : 1+(k:R k)≠0 := by
    intro hz
    have hd : k^2+1∣1+k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz)
    have h := Nat.le_of_dvd (by omega : 0<1+k) hd
    nlinarith
  choose f hf using (orient hk)
  have hinj : Function.Injective f := by
    intro s w he
    let i := weight h s.1.val s.2.val
    let j := weight h w.1.val w.2.val
    have hcross : (k:R k)^j*small k h s=(k:R k)^i*small k h w := by
      apply mul_left_cancel₀ hY
      calc
        _=(k:R k)^j*((1+(k:R k))*small k h s) := by ring
        _=(k:R k)^i*((1+(k:R k))*small k h w) := by rw [hf s,hf w,he];dsimp [i,j];ring
        _=_ := by ring
    have hunit : (k:R k)^(3*j)*(k:R k)^j=1 := by
      rw [←pow_add,show 3*j+j=4*j by ring,pow_mul,axis_four,one_pow]
    apply unique_orbit hk (3*j+i)
    calc
      _=(k:R k)^(3*j)*((k:R k)^j*small k h s) := by rw [←mul_assoc,hunit,one_mul]
      _=_ := by rw [hcross,pow_add,mul_assoc]
  let e : Cell h ≃ Cell h := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hprod := congrArg (fun F : Cell h → R k ↦ ∏ s, F s) (funext hf)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Finset.prod_pow_eq_pow_sum] at hprod
  have hsame : (∏ s : Cell h,small k h (f s))=∏ s : Cell h,small k h s := e.prod_comp _
  rw [hsame] at hprod
  apply mul_right_cancel₀ _ hprod
  apply Finset.prod_ne_zero_iff.mpr
  intro s _
  have hb := point_bound (show s.1.val<k by have := s.1.isLt;omega)
    (show s.2.val<k by have := s.2.isLt;omega)
  exact fun hz ↦ (Nat.not_dvd_of_pos_of_lt (by omega) hb) ((ZMod.natCast_eq_zero_iff _ _).mp hz)

end HaslerGaussianGrid
#print axioms HaslerGaussianGrid.product
