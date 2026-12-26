import OMAReductions.R_mo_404618_R2_H1_R2

-- Step mo-404618.R2.H1.R2.H1
-- Credit: @yi908478-oss
-- Source: https://mathoverflow.net/questions/404618/oscillator-in-langtons-ant
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375153
-- Credit: @kumagi (the reduction and the mask specifying this step)

/-!
For each of the 818 offsets selected by the reduction, check a meeting
time. The input for a check consists only of the time and a layout of
the empty board. The kernel runs both ants from time zero.

The bit numbered z represents a point on row z / w. A vertical move is
a change of u in the address, where u may be w or w ± 1. Shearing the
coordinates this way keeps a long diagonal path in a narrow strip.
Column zero is reserved. Every departure and the final positions avoid
it, so an address cannot cross a row boundary unnoticed. The guard
also prevents underflow. No periodic or reflecting boundary is used.
-/

namespace TwoFront
abbrev Cell := Int × Int
abbrev Color := Cell → Bool
structure Head where
  pos : Cell
  dir : Cell

structure State where
  board : Color
  ant : Bool → Head

def add (p q : Cell) : Cell := (p.1 + q.1, p.2 + q.2)
def flip (b : Color) (p : Cell) : Color := fun q => if q = p then !(b q) else b q

def advance (b : Color) (a : Head) : Head :=
  let d := if b a.pos then (-a.dir.2, a.dir.1) else (a.dir.2, -a.dir.1)
  ⟨add a.pos d, d⟩

def step (s : State) : State :=
  ⟨flip (flip s.board (s.ant false).pos) (s.ant true).pos,
    fun i => advance s.board (s.ant i)⟩

def run (s : State) : Nat → State
  | 0 => s
  | t+1 => step (run s t)

theorem run_add (s : State) (m n : Nat) : run s (m+n) = run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, run, run, ih]

theorem same_state (s t : State) :
    s = t ↔ s.board = t.board ∧ s.ant false = t.ant false ∧ s.ant true = t.ant true := by
  constructor
  · intro h
    subst t
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hb,hf,ht⟩
    have ha : s.ant = t.ant := by
      funext i
      cases i
      · exact hf
      · exact ht
    cases s
    cases t
    simp only at ha hb
    rw [ha,hb]

def initial (p q : Cell) : State :=
  ⟨fun _ => false, fun i => ⟨if i then q else p, (0,1)⟩⟩

end TwoFront

namespace PackedAnt
structure Trace where
  board : Nat
  p : Nat
  q : Nat
  d : Nat
  e : Nat
  bad : Nat

def guard (w u p : Nat) : Nat :=
  Nat.add (Nat.sub u p) (Nat.sub 1 (Nat.mod p w))

def tick (w u step flip : Nat) (s : Trace) : Trace :=
  let p := s.p
  let q := s.q
  let b := s.board
  let d := Nat.xor flip (Nat.xor s.d (Nat.land (Nat.shiftRight b p) 1))
  let e := Nat.xor flip (Nat.xor s.e (Nat.land (Nat.shiftRight b q) 1))
  let f := Nat.add step step
  ⟨Nat.xor b (Nat.xor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q)),
   Nat.sub (Nat.add p step) (Nat.mul d f), Nat.sub (Nat.add q step) (Nat.mul e f),
   d, e, Nat.add s.bad (Nat.add (guard w u p) (guard w u q))⟩

def power : Nat → Nat → Nat → Trace → Trace
  | 0, w, u, s => tick w u u 1 (tick w u 1 0 s)
  | k+1, w, u, s => power k w u (power k w u s)

def many : Nat → Nat → Nat → Nat → Trace → Trace
  | 0, _, _, _, s => s
  | k+1, n, w, u, s =>
    if n < 2^k then many k n w u s else many k (n-2^k) w u (power k w u s)

def aligned (w : Nat) (s : Trace) : Bool :=
  (s.bad == 0) && (Nat.add s.d s.e == 1) &&
  (Nat.add s.p 1 == Nat.add s.q (Nat.shiftLeft s.e 1)) &&
  (guard w 0 s.p == 0) && (guard w 0 s.q == 0)

def crossing (n w u p q : Nat) : Bool :=
  aligned w (tick w u 1 0 (many 16 n w u ⟨0,p,q,0,0,0⟩))
end PackedAnt

namespace PackedAnt

noncomputable def shadeAt (f : Nat → TwoFront.Cell) (B : Nat) : TwoFront.Color := by
  classical
  exact fun z => if h : ∃ i, f i = z then B.testBit (Classical.choose h) else false

theorem shade_read {f : Nat → TwoFront.Cell} (hf : ∀ i j, f i = f j ↔ i = j)
    (B i : Nat) : shadeAt f B (f i) = B.testBit i := by
  have h : ∃ j, f j = f i := ⟨i, rfl⟩
  unfold shadeAt
  rw [dif_pos h, (hf _ _).mp (Classical.choose_spec h)]

theorem shade_empty (f : Nat → TwoFront.Cell) : shadeAt f 0 = fun _ => false := by
  funext z
  unfold shadeAt
  split <;> simp

theorem shade_tick {f : Nat → TwoFront.Cell} (hf : ∀ i j, f i = f j ↔ i = j)
    (B p q : Nat) :
    shadeAt f (Nat.xor B (Nat.xor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q))) =
      TwoFront.flip (TwoFront.flip (shadeAt f B) (f p)) (f q) := by
  funext z
  by_cases h : ∃ i, f i = z
  · obtain ⟨i, rfl⟩ := h
    change shadeAt f (B ^^^ ((1 <<< p) ^^^ (1 <<< q))) (f i) = _
    simp only [TwoFront.flip, shade_read hf, hf, Nat.testBit_xor, Nat.one_shiftLeft,
      Nat.testBit_two_pow]
    by_cases hp : p = i <;> by_cases hq : q = i <;>
      simp [hp, hq, eq_comm (a := i)]
  · have hp : z ≠ f p := fun e => h ⟨p, e.symm⟩
    have hq : z ≠ f q := fun e => h ⟨q, e.symm⟩
    simp [TwoFront.flip, hp, hq, shadeAt, h]

theorem getbit (B p : Nat) : Nat.land (Nat.shiftRight B p) 1 = (B.testBit p).toNat := by
  change (B >>> p) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

end PackedAnt

namespace PackedAnt
open TwoFront

def pos (w u k p : Nat) : TwoFront.Cell :=
  ((p:Int) - ((p/w:Nat):Int)*u - ((k:Int) - ((k/w:Nat):Int)*u),
   ((p/w:Nat):Int) - ((k/w:Nat):Int))

theorem pos_inj (w u k p q : Nat) : pos w u k p = pos w u k q ↔ p = q := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [pos] at h₁ h₂
    have hd : p/w = q/w := by omega
    rw [hd] at h₁
    omega
  · rintro rfl
    rfl

private theorem row_delta {w p q : Nat} (hw : 1 < w)
    (hp : 0 < p%w) (hq : 0 < q%w) (m : Nat)
    (lo : p + w*m ≤ q+1) (hi : q ≤ p + w*m + 1) :
    q/w = p/w + m := by
  have pp := Nat.mod_add_div p w
  have qq := Nat.mod_add_div q w
  have lp := Nat.mod_lt p (by omega : 0 < w)
  have lq := Nat.mod_lt q (by omega : 0 < w)
  by_cases e : q/w < p/w + m
  · have h := Nat.mul_le_mul_left w (show q/w + 1 ≤ p/w + m from e)
    rw [Nat.mul_succ, Nat.mul_add] at h
    omega
  by_cases e' : p/w + m < q/w
  · have h := Nat.mul_le_mul_left w (show p/w + m + 1 ≤ q/w from e')
    rw [Nat.mul_succ, Nat.mul_add] at h
    omega
  omega

theorem pos_right {w u k p q : Nat} (hw : 1 < w) (hu : w ≤ u+1) (hv : u ≤ w+1)
    (hp : 0 < p%w) (hq : 0 < q%w) (he : q = p+1) :
    pos w u k q = TwoFront.add (pos w u k p) (1,0) := by
  -- Keep the same stride hypotheses as pos_up for both move directions.
  have _bounds := And.intro hu hv
  have hd : q/w = p/w := row_delta hw hp hq 0 (by omega) (by omega)
  simp only [pos, TwoFront.add, hd, Prod.mk.injEq]
  constructor <;> omega

theorem pos_up {w u k p q : Nat} (hw : 1 < w) (hu : w ≤ u+1) (hv : u ≤ w+1)
    (hp : 0 < p%w) (hq : 0 < q%w) (he : q = p+u) :
    pos w u k q = TwoFront.add (pos w u k p) (0,1) := by
  have hd : q/w = p/w + 1 := row_delta hw hp hq 1 (by omega) (by omega)
  simp only [pos, TwoFront.add, hd, Prod.mk.injEq, Int.natCast_add,
    Int.natCast_one, Int.add_mul, Int.one_mul]
  constructor <;> omega

end PackedAnt

namespace PackedAnt
open TwoFront
structure Width (w u : Nat) : Prop where
  hw : 1 < w
  hu : w ≤ u+1
  hv : u ≤ w+1

def heading (h : Bool) (d : Nat) : Cell :=
  if h then (if d = 0 then 1 else -1, 0) else (0, if d = 0 then 1 else -1)

noncomputable def decode (w u k : Nat) (h : Bool) (s : Trace) : State :=
  ⟨shadeAt (pos w u k) s.board, fun i =>
    if i then ⟨pos w u k s.q, heading h s.e⟩ else ⟨pos w u k s.p, heading h s.d⟩⟩

def Good (w : Nat) (s : Trace) : Prop := s.bad = 0 ∧ 0 < s.p%w ∧ 0 < s.q%w
def Small (s : Trace) : Prop := s.d < 2 ∧ s.e < 2

theorem guard_eq (w u p : Nat) : guard w u p = 0 ↔ u ≤ p ∧ 0 < p%w := by
  change (u-p)+(1-p%w) = 0 ↔ _
  omega

def turn (h : Bool) (d B p : Nat) : Nat :=
  Nat.xor h.toNat (Nat.xor d (Nat.land (Nat.shiftRight B p) 1))

def hop (r p s : Nat) : Nat := Nat.sub (Nat.add p r) (Nat.mul s (Nat.add r r))

theorem head_step {w u k d p q B : Nat} (h : Bool) (W : Width w u)
    (sd : d < 2) (hp : u ≤ p) (hp' : 0 < p % w) (hq : 0 < q % w)
    (e : q = hop (if h then u else 1) p (turn h d B p)) :
    turn h d B p < 2 ∧
    (⟨pos w u k q, heading (!h) (turn h d B p)⟩ : Head) =
      advance (shadeAt (pos w u k) B) ⟨pos w u k p, heading h d⟩ := by
  have h1 : 0 < u := by have := W.hw; have := W.hu; omega
  have v := shade_read (pos_inj w u k) B p
  unfold advance
  simp only [turn, getbit, v]
  simp only [hop,turn,getbit,Nat.sub_eq,Nat.add_eq,Nat.mul_eq] at e
  have he : d=0 ∨ d=1 := by omega
  have left (a : q+1=p) : pos w u k q = TwoFront.add (pos w u k p) (-1,0) := by
    have b := pos_right (k := k) W.hw W.hu W.hv hq hp' a.symm
    rw [b]; apply Prod.ext <;> simp [TwoFront.add] <;> omega
  have down (a : q+u=p) : pos w u k q = TwoFront.add (pos w u k p) (0,-1) := by
    have b := pos_up (k := k) W.hw W.hu W.hv hq hp' a.symm
    rw [b]; apply Prod.ext <;> simp [TwoFront.add] <;> omega
  rcases he with rfl|rfl <;> cases h <;> cases ec : B.testBit p <;>
    simp [ec,heading,Bool.toNat,Nat.xor_eq] at e ⊢
  all_goals first
    | exact pos_right W.hw W.hu W.hv hp' hq (by omega)
    | exact pos_up W.hw W.hu W.hv hp' hq (by omega)
    | exact left (by omega)
    | exact down (by omega)

def hopWidth (h : Bool) (u : Nat) : Nat := if h then u else 1
def stepT (w u : Nat) (h : Bool) (s : Trace) := tick w u (hopWidth h u) h.toNat s

theorem earlier {w u : Nat} {h : Bool} {s : Trace} (hgood : Good w (stepT w u h s)) :
    Good w s ∧ u ≤ s.p ∧ u ≤ s.q := by
  have he : Nat.add s.bad (Nat.add (guard w u s.p) (guard w u s.q)) = 0 := hgood.1
  simp only [Nat.add_eq, Nat.add_eq_zero_iff, guard_eq] at he
  exact ⟨⟨he.1,he.2.1.2,he.2.2.2⟩,he.2.1.1,he.2.2.1⟩

theorem one {w u : Nat} (k : Nat) (h : Bool) (s : Trace)
    (W : Width w u) (sd : Small s) (hg : Good w (stepT w u h s)) :
    Small (stepT w u h s) ∧ decode w u k (!h) (stepT w u h s) =
      TwoFront.step (decode w u k h s) := by
  obtain ⟨old,up,uq⟩ := earlier hg
  have l := head_step (k:=k) (B:=s.board) h W sd.1 up old.2.1 hg.2.1 rfl
  have r := head_step (k:=k) (B:=s.board) h W sd.2 uq old.2.2 hg.2.2 rfl
  exact ⟨⟨l.1,r.1⟩,(same_state _ _).mpr ⟨shade_tick (pos_inj w u k) s.board s.p s.q,l.2,r.2⟩⟩

end PackedAnt

namespace PackedAnt
open TwoFront

def Acts (w u k n : Nat) (a b : Trace) : Prop :=
  Good w b → Good w a ∧ (Small a → Small b ∧
    decode w u k false b = run (decode w u k false a) n)

theorem compose {w u k n m t : Nat} {a b c : Trace}
    (x : Acts w u k n a b) (y : Acts w u k m b c) (h : t = n + m) :
    Acts w u k t a c := by
  intro hc
  obtain ⟨hb,fb⟩ := y hc
  obtain ⟨ha,fa⟩ := x hb
  refine ⟨ha,fun sa => ?_⟩
  obtain ⟨sb,eb⟩ := fa sa
  obtain ⟨sc,ec⟩ := fb sb
  rw [h,run_add,← eb]
  exact ⟨sc,ec⟩

theorem power_spec {w u : Nat} (k t : Nat) (W : Width w u) (s : Trace) :
    Acts w u k (2 * 2^t) s (power t w u s) := by
  induction t generalizing s with
  | zero =>
    change Acts w u k 2 s (stepT w u true (stepT w u false s))
    intro hg
    have ep := (earlier hg).1
    refine ⟨(earlier ep).1,fun hs => ?_⟩
    obtain ⟨h1,e1⟩ := one k false s W hs ep
    obtain ⟨h2,e2⟩ := one k true _ W h1 hg
    change decode w u k true _ = _ at e1
    rw [e1] at e2
    exact ⟨h2,e2⟩
  | succ t ih =>
    rw [power]
    exact compose (ih _) (ih _) (by rw [Nat.pow_succ]; omega)

theorem many_spec {w u : Nat} (k t n : Nat) (W : Width w u) (s : Trace)
    (hn : n < 2^t) : Acts w u k (2*n) s (many t n w u s) := by
  induction t generalizing n s with
  | zero =>
    rw [Nat.pow_zero] at hn
    have : n=0 := by omega
    subst n
    exact fun h => ⟨h,fun a => ⟨a,rfl⟩⟩
  | succ t ih =>
    rw [many]
    split
    · exact ih _ _ (by assumption)
    · rw [Nat.pow_succ] at hn
      exact compose (power_spec k t W s) (ih _ _ (by omega)) (by omega)

def Meet (s : State) : Prop :=
  (s.ant false).pos = ((s.ant true).pos.1 - (s.ant true).dir.1,
      (s.ant true).pos.2 - (s.ant true).dir.2) ∧
  (s.ant false).dir = (-(s.ant true).dir.1, -(s.ant true).dir.2)

theorem aligned_spec {w u : Nat} (k : Nat) (W : Width w u) (s : Trace)
    (h : aligned w s = true) : Good w s ∧ Meet (decode w u k true s) := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq,guard_eq,Nat.add_eq,Nat.shiftLeft_eq',
             Nat.shiftLeft_eq] at h
  obtain ⟨⟨⟨⟨hb,he⟩,hp⟩,⟨_,ha⟩⟩,⟨_,hd⟩⟩ := h
  refine ⟨⟨hb,ha,hd⟩,?_⟩
  have z : s.d = 0 ∧ s.e = 1 ∨ s.d = 1 ∧ s.e = 0 := by omega
  rcases z with ⟨d,e⟩|⟨d,e⟩
  · have rel := pos_right (k:=k) W.hw W.hu W.hv hd ha (by omega)
    simp [Meet,decode,heading,d,e,rel,TwoFront.add]
  · have rel := pos_right (k:=k) W.hw W.hu W.hv ha hd (by omega)
    simp [Meet,decode,heading,d,e,rel,TwoFront.add]

def Hit (x y : Int) : Prop :=
  ∃ m : Nat, m ≤ 70347 ∧ Meet (run (initial (0,0) (x,y)) m)

def well (x y : Int) (n w u p q : Nat) : Bool :=
  decide (2*n+1 ≤ 70347 ∧ 1 < w ∧ w ≤ u+1 ∧ u ≤ w+1 ∧ pos w u p q = (x,y))

theorem verified (x y : Int) (n w u p q : Nat)
    (ok : well x y n w u p q = true)
    (h : crossing n w u p q = true) : Hit x y := by
  unfold well at ok
  obtain ⟨hn,hw,hu,hv,hpos⟩ := of_decide_eq_true ok
  have W : Width w u := ⟨hw,hu,hv⟩
  let a : Trace := ⟨0,p,q,0,0,0⟩
  let b := many 16 n w u a
  have hi : decode w u p false a = initial (0,0) (x,y) := by
    refine (same_state _ _).mpr ⟨shade_empty _,?_,?_⟩
    · simp [decode, a, initial, pos, heading]
    · simp [decode, a, initial, heading, hpos]
  obtain ⟨hg,hm⟩ := aligned_spec p W (stepT w u false b) h
  have hh : n < 2^16 := by omega
  obtain ⟨sd,eq⟩ := ((many_spec p 16 n W a hh) (earlier hg).1).2 (show Small a from ⟨show 0 < 2 by decide, show 0 < 2 by decide⟩)
  have final := (one p false b W sd hg).2
  refine ⟨2*n+1,hn,?_⟩
  rw [run, ← hi, ← eq, ← final]
  exact hm

end PackedAnt

namespace PackedAnt
set_option maxRecDepth 8192 in
theorem cross0 : crossing 11119 97 97 6035 2350 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross1 : crossing 7990 63 63 3800 1533 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross2 : crossing 5914 62 62 3625 1518 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross3 : crossing 2787 40 40 2050 771 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross4 : crossing 4573 56 56 3047 1368 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross5 : crossing 6246 82 83 12262 10105 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross6 : crossing 2156 37 37 1268 381 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross7 : crossing 1494 33 33 1033 308 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross8 : crossing 19320 117 118 6162 3803 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross9 : crossing 2722 37 37 1122 457 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross10 : crossing 2561 43 43 1484 797 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross11 : crossing 590 25 25 560 211 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross12 : crossing 200 18 18 368 153 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross13 : crossing 194 20 20 368 169 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross14 : crossing 223 18 18 280 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross15 : crossing 79 14 14 174 91 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross16 : crossing 40 11 11 126 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross17 : crossing 5 9 9 49 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross18 : crossing 3 8 8 26 27 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross19 : crossing 35 13 13 86 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross20 : crossing 57 13 13 83 162 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross21 : crossing 47 12 12 77 174 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross22 : crossing 1770 35 35 438 789 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross23 : crossing 1178 35 35 299 720 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross24 : crossing 794 27 27 416 795 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross25 : crossing 888 30 30 250 731 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross26 : crossing 3074 46 46 564 1577 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross27 : crossing 2512 38 38 390 1303 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross28 : crossing 2349 37 37 528 1491 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross29 : crossing 6050 49 49 1193 2566 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross30 : crossing 3690 47 47 1143 2554 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross31 : crossing 17673 119 120 4566 8887 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross32 : crossing 8070 129 128 11649 7044 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross33 : crossing 6269 89 89 6106 3083 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross34 : crossing 8246 62 62 3190 1209 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross35 : crossing 2686 41 41 2019 792 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross36 : crossing 3973 53 53 2774 1293 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross37 : crossing 8634 86 87 13636 11377 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross38 : crossing 4861 79 79 3651 1758 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross39 : crossing 1481 35 35 1095 328 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross40 : crossing 1976 52 52 1518 481 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross41 : crossing 1173 40 40 1050 333 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross42 : crossing 829 32 32 778 269 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross43 : crossing 1027 27 27 604 229 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross44 : crossing 2555 111 111 9968 8639 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross45 : crossing 244 21 21 385 178 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross46 : crossing 90 17 17 244 111 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross47 : crossing 68 16 16 199 106 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross48 : crossing 60 15 15 156 99 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross49 : crossing 590 28 28 372 319 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross50 : crossing 7 11 11 48 51 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross51 : crossing 119 18 18 167 206 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross52 : crossing 77 14 14 89 148 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross53 : crossing 82 16 16 103 202 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross54 : crossing 493 25 25 362 565 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross55 : crossing 121 17 17 143 316 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross56 : crossing 758 30 30 403 766 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross57 : crossing 1786 39 39 324 873 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross58 : crossing 1635 36 36 374 953 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross59 : crossing 12257 126 127 4332 6621 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross60 : crossing 1415 35 35 325 1098 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross61 : crossing 7251 123 123 10165 13120 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross62 : crossing 7529 95 94 17239 19686 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross63 : crossing 2357 37 37 528 1567 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross64 : crossing 6821 103 103 2325 5418 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross65 : crossing 5133 53 53 1290 2989 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross66 : crossing 7265 63 63 1538 3683 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross67 : crossing 6418 112 112 7243 2768 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross68 : crossing 9215 71 71 4917 2224 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross69 : crossing 6861 62 62 3738 1511 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross70 : crossing 12376 59 59 3560 1559 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross71 : crossing 8246 64 64 3292 1249 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross72 : crossing 2845 44 44 2166 851 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross73 : crossing 6539 103 102 5376 2525 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross74 : crossing 2349 42 42 1690 603 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross75 : crossing 2342 42 42 1606 603 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross76 : crossing 1975 44 44 1374 411 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross77 : crossing 2174 62 62 1932 697 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross78 : crossing 8267 60 60 2239 1164 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross79 : crossing 1375 41 41 998 347 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross80 : crossing 465 26 26 582 223 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross81 : crossing 787 29 29 678 335 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross82 : crossing 357 24 24 487 252 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross83 : crossing 699 31 31 689 446 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross84 : crossing 404 25 25 335 190 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross85 : crossing 108 18 18 187 120 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross86 : crossing 270 23 23 309 268 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross87 : crossing 493 30 30 524 529 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross88 : crossing 73 16 16 101 138 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross89 : crossing 150 18 18 114 191 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross90 : crossing 149 21 21 175 306 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross91 : crossing 116 19 19 159 316 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross92 : crossing 451 23 23 191 426 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross93 : crossing 230 21 21 175 432 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross94 : crossing 644 29 29 242 653 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross95 : crossing 743 30 30 250 735 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross96 : crossing 839 34 34 282 899 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross97 : crossing 1495 40 40 330 1135 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross98 : crossing 1564 37 37 380 1199 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross99 : crossing 2348 47 47 480 1613 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross100 : crossing 2681 39 39 790 1809 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross101 : crossing 2347 39 39 556 1653 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross102 : crossing 3758 44 44 1068 2393 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross103 : crossing 15714 115 116 48105 51822 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross104 : crossing 6064 93 93 2288 5455 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross105 : crossing 9912 118 117 17649 21866 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross106 : crossing 6504 116 116 7733 2868 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross107 : crossing 9530 61 61 3924 1735 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross108 : crossing 4239 54 54 2880 1051 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross109 : crossing 2739 46 46 2356 891 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross110 : crossing 2670 45 45 2125 872 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross111 : crossing 2391 44 44 1770 633 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross112 : crossing 6998 60 60 2606 1173 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross113 : crossing 1932 39 39 1219 368 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross114 : crossing 1568 38 38 1076 323 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross115 : crossing 3413 65 66 7376 6195 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross116 : crossing 4225 57 57 2012 1107 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross117 : crossing 838 36 36 802 305 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross118 : crossing 223 24 24 488 207 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross119 : crossing 238 24 24 440 207 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross120 : crossing 706 30 30 728 495 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross121 : crossing 384 25 25 359 216 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross122 : crossing 86 20 20 206 133 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross123 : crossing 842 44 44 495 414 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross124 : crossing 101 22 22 161 168 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross125 : crossing 766 34 34 385 460 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross126 : crossing 111 21 21 154 245 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross127 : crossing 114 21 21 175 308 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross128 : crossing 706 35 35 469 756 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross129 : crossing 162 23 23 191 428 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross130 : crossing 328 26 26 216 535 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross131 : crossing 878 29 29 472 885 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross132 : crossing 694 34 34 282 833 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross133 : crossing 819 37 37 306 979 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross134 : crossing 1722 39 39 361 1148 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross135 : crossing 2584 49 49 500 1585 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross136 : crossing 7780 92 93 14099 16338 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross137 : crossing 2381 41 41 584 1657 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross138 : crossing 9317 88 89 9519 12018 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross139 : crossing 6315 48 48 1214 2661 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross140 : crossing 5604 73 73 1785 4128 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross141 : crossing 5519 80 80 4999 1968 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross142 : crossing 8519 72 72 4338 1755 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross143 : crossing 7569 70 70 3946 1575 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross144 : crossing 5009 66 66 4366 2263 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross145 : crossing 3090 52 52 2562 1011 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross146 : crossing 6180 107 106 5584 2625 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross147 : crossing 3561 52 52 2354 1011 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross148 : crossing 2344 46 46 1758 663 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross149 : crossing 1758 45 45 1405 424 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross150 : crossing 4975 69 69 2290 919 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross151 : crossing 1063 38 38 922 323 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross152 : crossing 457 30 30 670 259 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross153 : crossing 678 34 34 691 292 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross154 : crossing 598 32 32 587 276 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross155 : crossing 196 26 26 424 225 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross156 : crossing 1132 37 37 716 503 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross157 : crossing 152 25 25 257 216 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross158 : crossing 224 25 25 307 316 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross159 : crossing 853 33 33 338 479 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross160 : crossing 7159 68 69 1400 1823 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross161 : crossing 162 25 25 207 416 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross162 : crossing 1055 35 35 291 650 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross163 : crossing 3655 54 54 1049 1706 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross164 : crossing 1079 37 37 347 874 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross165 : crossing 2754 36 36 586 1171 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross166 : crossing 922 38 38 314 1007 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross167 : crossing 6523 66 66 1282 2743 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross168 : crossing 2356 43 43 612 1653 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross169 : crossing 5962 104 104 2506 5219 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross170 : crossing 7845 78 77 9165 11330 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross171 : crossing 4238 56 56 1082 2771 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross172 : crossing 5881 86 86 2109 4870 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross173 : crossing 6411 118 118 7863 2918 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross174 : crossing 8012 138 137 15768 10299 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross175 : crossing 7343 79 79 4916 1925 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross176 : crossing 13033 77 77 4654 1893 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross177 : crossing 9963 97 98 5483 2162 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross178 : crossing 3353 60 60 3250 1341 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross179 : crossing 3029 54 54 2660 1051 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross180 : crossing 10635 130 129 6801 3200 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross181 : crossing 3135 53 53 2398 1031 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross182 : crossing 2588 48 48 1930 789 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross183 : crossing 1999 43 43 1343 408 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross184 : crossing 2086 56 56 1637 528 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross185 : crossing 5871 68 68 2065 852 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross186 : crossing 3603 48 48 1691 934 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross187 : crossing 831 40 40 890 341 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross188 : crossing 2107 47 47 1094 541 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross189 : crossing 399 32 32 586 277 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross190 : crossing 238 28 28 456 243 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross191 : crossing 624 33 33 472 285 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross192 : crossing 875 34 34 620 495 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross193 : crossing 433 30 30 308 259 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross194 : crossing 145 27 27 223 234 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross195 : crossing 4882 73 73 920 1077 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross196 : crossing 4962 73 73 1637 1940 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross197 : crossing 277 29 29 240 425 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross198 : crossing 572 35 35 290 581 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross199 : crossing 693 35 35 395 756 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross200 : crossing 644 35 35 290 721 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross201 : crossing 1788 43 43 835 1448 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross202 : crossing 3554 54 54 885 1760 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross203 : crossing 1345 44 44 406 1209 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross204 : crossing 9292 154 153 2423 5494 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross205 : crossing 1655 43 43 483 1440 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross206 : crossing 2687 45 45 865 1956 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross207 : crossing 2384 45 45 640 1821 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross208 : crossing 4856 56 56 1080 2659 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross209 : crossing 2747 46 46 884 2275 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross210 : crossing 5467 70 70 1707 3958 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross211 : crossing 20060 124 123 50665 54858 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross212 : crossing 6378 118 118 7861 2918 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross213 : crossing 5431 70 70 4498 1711 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross214 : crossing 6010 64 64 3986 1567 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross215 : crossing 35173 169 168 11034 4999 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross216 : crossing 2873 54 54 2926 1211 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross217 : crossing 7787 74 74 4093 1886 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross218 : crossing 13159 130 129 7451 4110 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross219 : crossing 8723 128 127 6185 3150 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross220 : crossing 4148 58 58 1875 612 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross221 : crossing 3693 59 59 1961 794 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross222 : crossing 3373 46 46 1621 898 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross223 : crossing 1225 42 42 934 359 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross224 : crossing 1824 65 65 1593 826 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross225 : crossing 729 37 37 676 319 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross226 : crossing 464 37 37 602 319 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross227 : crossing 826 39 39 559 338 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross228 : crossing 429 33 33 404 285 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross229 : crossing 669 35 35 360 303 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross230 : crossing 677 39 39 325 338 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross231 : crossing 410 32 32 264 341 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross232 : crossing 539 37 37 306 467 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross233 : crossing 348 32 32 264 469 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross234 : crossing 525 37 37 306 615 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross235 : crossing 879 37 37 306 689 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross236 : crossing 1030 44 44 408 949 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross237 : crossing 1164 54 54 888 1657 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross238 : crossing 959 43 43 354 1055 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross239 : crossing 1298 52 52 426 1375 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross240 : crossing 1534 45 45 415 1328 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross241 : crossing 12553 101 101 2269 4504 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross242 : crossing 2171 47 47 480 1621 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross243 : crossing 3924 48 48 922 2183 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross244 : crossing 4632 58 58 1118 2755 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross245 : crossing 6515 111 111 2841 6406 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross246 : crossing 8688 142 141 19916 14291 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross247 : crossing 12057 140 139 8988 3721 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross248 : crossing 5910 65 65 3596 1271 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross249 : crossing 15641 73 73 4329 1862 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross250 : crossing 2874 56 56 3034 1257 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross251 : crossing 5447 61 61 3006 1191 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross252 : crossing 13857 134 133 7009 3300 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross253 : crossing 8680 132 131 6641 3250 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross254 : crossing 8914 72 72 4489 2776 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross255 : crossing 1219 47 47 1373 448 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross256 : crossing 4307 60 60 2236 1171 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross257 : crossing 3366 51 51 1391 590 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross258 : crossing 7571 87 86 3077 1888 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross259 : crossing 1068 44 44 890 377 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross260 : crossing 478 39 39 712 337 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross261 : crossing 503 39 39 634 337 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross262 : crossing 859 41 41 586 355 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross263 : crossing 562 39 39 478 337 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross264 : crossing 537 39 39 400 337 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross265 : crossing 507 36 36 298 313 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross266 : crossing 639 39 39 400 493 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross267 : crossing 657 39 39 361 532 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross268 : crossing 617 39 39 322 571 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross269 : crossing 971 39 39 400 727 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross270 : crossing 639 39 39 361 766 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross271 : crossing 2758 73 73 760 1651 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross272 : crossing 1068 46 46 378 1037 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross273 : crossing 2399 48 48 394 1177 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross274 : crossing 1325 47 47 433 1294 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross275 : crossing 1521 47 47 433 1388 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross276 : crossing 5625 61 61 1606 2963 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross277 : crossing 7810 103 104 2493 5004 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross278 : crossing 2683 50 50 960 2275 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross279 : crossing 7703 112 111 5997 9342 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross280 : crossing 7110 147 147 10976 4819 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross281 : crossing 14247 85 85 5299 2086 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross282 : crossing 2752 56 56 2866 1091 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross283 : crossing 9151 83 83 4593 2120 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross284 : crossing 6508 108 107 5204 2225 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross285 : crossing 9236 134 133 6741 3300 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross286 : crossing 3371 52 52 1778 547 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross287 : crossing 16804 126 127 5221 2444 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross288 : crossing 2381 57 57 1834 711 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross289 : crossing 11018 101 100 17615 15832 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross290 : crossing 1987 52 52 1362 547 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross291 : crossing 3114 71 71 1654 677 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross292 : crossing 4358 63 63 1788 1049 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross293 : crossing 1592 49 49 1336 863 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross294 : crossing 472 41 41 666 355 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross295 : crossing 500 41 41 584 355 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross296 : crossing 1750 53 53 1177 982 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross297 : crossing 497 41 41 420 355 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross298 : crossing 519 41 41 338 355 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross299 : crossing 750 41 41 338 437 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross300 : crossing 1025 43 43 354 543 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross301 : crossing 817 46 46 378 671 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross302 : crossing 801 46 46 378 763 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross303 : crossing 1666 52 52 426 963 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross304 : crossing 907 46 46 378 947 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross305 : crossing 808 46 46 378 1039 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross306 : crossing 813 46 46 378 1131 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross307 : crossing 2327 60 60 551 1648 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross308 : crossing 1564 49 49 500 1497 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross309 : crossing 2581 53 53 648 1937 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross310 : crossing 5308 63 63 1214 2869 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross311 : crossing 7610 94 94 2304 4953 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross312 : crossing 8683 64 64 1554 3491 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross313 : crossing 5610 92 92 2251 5212 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross314 : crossing 10954 90 90 6138 2737 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross315 : crossing 5323 70 70 3872 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross316 : crossing 2874 60 60 3250 1349 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross317 : crossing 5261 68 68 3758 1737 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross318 : crossing 11234 146 145 7641 3600 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross319 : crossing 3127 58 58 2620 1131 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross320 : crossing 3178 58 58 2504 1131 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross321 : crossing 2087 54 54 1738 569 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross322 : crossing 2558 52 52 2351 1330 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross323 : crossing 2165 51 51 1285 488 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross324 : crossing 1711 64 64 1546 669 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross325 : crossing 2112 53 53 1125 508 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross326 : crossing 2164 54 54 1201 788 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross327 : crossing 529 43 43 612 373 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross328 : crossing 13158 177 178 46154 45461 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross329 : crossing 8271 83 84 20788 20639 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross330 : crossing 2035 66 66 604 623 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross331 : crossing 540 43 43 354 459 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross332 : crossing 776 48 48 394 605 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross333 : crossing 1133 51 51 418 845 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross334 : crossing 1090 50 50 410 929 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross335 : crossing 2292 57 57 580 1283 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross336 : crossing 6627 61 61 1541 2414 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross337 : crossing 1727 54 54 496 1379 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross338 : crossing 1465 54 54 496 1487 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross339 : crossing 1412 51 51 469 1508 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross340 : crossing 3869 63 63 895 2300 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross341 : crossing 7153 66 66 1277 2880 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross342 : crossing 4737 67 67 1292 3053 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross343 : crossing 7010 86 86 2096 4523 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross344 : crossing 7135 110 111 2663 6012 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross345 : crossing 6299 104 104 3069 6416 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross346 : crossing 5662 96 96 2349 5632 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross347 : crossing 14846 78 78 5166 2067 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross348 : crossing 10937 90 90 6138 2739 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross349 : crossing 4248 68 68 3758 1331 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross350 : crossing 14387 131 130 8679 4280 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross351 : crossing 2716 59 59 2901 1152 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross352 : crossing 4307 61 61 3427 1740 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross353 : crossing 11039 146 145 7349 3600 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross354 : crossing 2430 58 58 2214 843 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross355 : crossing 2455 58 58 2156 901 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross356 : crossing 2396 58 58 2040 901 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross357 : crossing 2988 59 59 1900 859 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross358 : crossing 1149 53 53 1335 508 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross359 : crossing 2399 55 55 1277 528 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross360 : crossing 1759 53 53 1229 614 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross361 : crossing 2079 56 56 1130 591 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross362 : crossing 2366 63 63 1459 976 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross363 : crossing 9948 109 108 3311 2684 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross364 : crossing 1096 50 50 860 681 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross365 : crossing 1270 53 53 593 508 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross366 : crossing 668 47 47 386 407 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross367 : crossing 953 50 50 610 731 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross368 : crossing 771 50 50 410 631 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross369 : crossing 2651 58 58 648 1017 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross370 : crossing 794 50 50 410 831 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross371 : crossing 1965 57 57 926 1517 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross372 : crossing 845 50 50 410 1031 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross373 : crossing 2308 53 53 964 1727 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross374 : crossing 1647 53 53 487 1462 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross375 : crossing 1647 53 53 593 1674 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross376 : crossing 2476 53 53 805 1992 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross377 : crossing 9789 80 80 1947 4048 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross378 : crossing 9477 90 90 2188 4729 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross379 : crossing 5711 97 97 2372 5303 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross380 : crossing 5870 106 106 3445 6858 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross381 : crossing 5752 101 101 2573 6028 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross382 : crossing 5738 102 102 2701 6394 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross383 : crossing 5761 73 73 4690 1793 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross384 : crossing 4567 70 70 3868 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross385 : crossing 2764 62 62 3172 1211 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross386 : crossing 3090 65 65 3260 1593 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross387 : crossing 7156 67 67 3765 2314 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross388 : crossing 14798 94 94 4447 2590 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross389 : crossing 2113 57 57 1606 603 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross390 : crossing 1360 55 55 1385 528 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross391 : crossing 5656 74 74 2759 1746 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross392 : crossing 1515 56 56 1187 538 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross393 : crossing 1702 55 55 1165 638 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross394 : crossing 1564 55 55 945 528 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross395 : crossing 1767 55 55 945 638 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross396 : crossing 5045 67 67 1291 1046 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross397 : crossing 1222 55 55 505 528 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross398 : crossing 856 52 52 426 553 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross399 : crossing 811 52 52 426 657 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross400 : crossing 876 52 52 426 761 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross401 : crossing 1575 58 58 532 1019 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross402 : crossing 2361 55 55 505 1078 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross403 : crossing 1316 55 55 505 1188 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross404 : crossing 8801 85 85 1815 3028 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross405 : crossing 1803 55 55 505 1408 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross406 : crossing 2141 60 60 615 1718 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross407 : crossing 1994 59 59 840 2043 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross408 : crossing 3189 57 57 580 1971 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross409 : crossing 4238 70 70 1348 3191 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross410 : crossing 5501 94 94 2295 5326 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross411 : crossing 5968 112 112 4089 7920 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross412 : crossing 5652 100 100 2445 6068 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross413 : crossing 5796 106 106 3019 7070 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross414 : crossing 6584 138 138 9182 3411 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross415 : crossing 18599 157 156 10390 4487 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross416 : crossing 6386 87 87 4818 1711 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross417 : crossing 26843 126 126 7965 3706 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross418 : crossing 4489 78 78 4002 1531 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross419 : crossing 3267 64 64 2890 1251 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross420 : crossing 2581 62 62 2490 1027 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross421 : crossing 3367 64 64 2634 1251 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross422 : crossing 5379 69 69 2706 1351 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross423 : crossing 3032 62 62 2428 1337 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross424 : crossing 2149 59 59 2075 1156 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross425 : crossing 1468 57 57 1093 548 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross426 : crossing 12863 109 108 4954 4115 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross427 : crossing 1631 57 57 865 548 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross428 : crossing 2583 65 65 1115 880 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross429 : crossing 4721 68 68 1449 1474 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross430 : crossing 1220 57 57 523 776 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross431 : crossing 7038 101 102 15076 15713 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross432 : crossing 2228 60 60 2470 2975 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross433 : crossing 1640 57 57 637 1232 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross434 : crossing 4562 84 84 1377 2410 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross435 : crossing 2312 57 57 1093 1916 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross436 : crossing 1705 57 57 637 1574 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross437 : crossing 1650 57 57 637 1688 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross438 : crossing 2756 59 59 600 1923 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross439 : crossing 6074 72 72 1746 3499 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross440 : crossing 4226 72 72 1386 3283 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross441 : crossing 6136 76 76 1842 3995 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross442 : crossing 6272 125 125 5693 9468 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross443 : crossing 6064 117 117 4389 8158 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross444 : crossing 5552 98 98 2393 5750 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross445 : crossing 6026 116 116 4467 8668 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross446 : crossing 5730 104 104 2751 6728 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross447 : crossing 6611 122 122 5067 9972 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross448 : crossing 12669 174 173 12904 6357 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross449 : crossing 4656 74 74 4088 1451 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross450 : crossing 12920 147 146 27087 22150 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross451 : crossing 20877 170 169 10241 4860 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross452 : crossing 2768 66 66 3244 1291 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross453 : crossing 5278 70 70 3304 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross454 : crossing 2751 66 66 2980 1291 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross455 : crossing 2693 65 65 2805 1272 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross456 : crossing 6827 82 82 3388 1611 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross457 : crossing 4537 68 68 2662 1329 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross458 : crossing 2663 68 68 2458 1261 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross459 : crossing 2666 67 67 2288 1243 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross460 : crossing 6822 83 83 3506 2371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross461 : crossing 3754 71 71 2712 1887 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross462 : crossing 3986 66 66 1335 702 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross463 : crossing 3576 72 72 2246 1697 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross464 : crossing 2843 68 68 1581 1200 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross465 : crossing 11518 287 287 29571 28450 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross466 : crossing 2003 59 59 1013 922 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross467 : crossing 3268 68 68 1445 1472 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross468 : crossing 2978 62 62 943 1094 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross469 : crossing 1478 59 59 541 804 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross470 : crossing 1819 59 59 600 981 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross471 : crossing 4023 80 80 4332 4999 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross472 : crossing 4233 62 62 817 1464 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross473 : crossing 2161 61 61 620 1379 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross474 : crossing 18962 370 369 58850 64043 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross475 : crossing 10217 131 130 1492 3599 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross476 : crossing 2192 61 61 620 1745 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross477 : crossing 16786 196 196 4407 8354 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross478 : crossing 5127 80 80 1544 3331 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross479 : crossing 11789 112 113 2151 4890 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross480 : crossing 7215 80 80 1940 4047 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross481 : crossing 5968 116 116 4233 8204 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross482 : crossing 5610 102 102 2491 6190 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross483 : crossing 6078 120 120 4861 9448 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross484 : crossing 5766 108 108 3073 7420 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross485 : crossing 6064 119 119 4463 9488 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross486 : crossing 9603 158 157 23420 16855 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross487 : crossing 8024 86 86 5522 2111 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross488 : crossing 6169 129 129 8059 3186 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross489 : crossing 4545 76 76 4198 1491 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross490 : crossing 10691 79 79 4208 1551 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross491 : crossing 4345 77 77 4022 1741 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross492 : crossing 3786 68 68 3206 1331 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross493 : crossing 5636 71 71 3631 2098 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross494 : crossing 3184 68 68 2526 1331 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross495 : crossing 2666 69 69 2356 1281 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross496 : crossing 3419 68 68 2258 1607 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross497 : crossing 10886 80 80 4254 3643 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross498 : crossing 3071 68 68 1914 1535 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross499 : crossing 4764 69 69 2084 1837 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross500 : crossing 3445 72 72 1526 1411 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross501 : crossing 7152 116 116 5268 5297 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross502 : crossing 6507 70 70 1900 2069 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross503 : crossing 3032 68 68 1302 1603 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross504 : crossing 5359 70 70 1482 1931 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross505 : crossing 3019 65 65 922 1471 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross506 : crossing 3074 72 72 1382 2275 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross507 : crossing 6038 74 74 1644 2709 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross508 : crossing 3109 72 72 1382 2563 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross509 : crossing 5343 76 76 1842 3391 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross510 : crossing 4723 76 76 1462 3163 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross511 : crossing 6631 80 80 1938 3887 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross512 : crossing 5896 98 98 2389 4966 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross513 : crossing 5548 102 102 2489 5374 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross514 : crossing 6651 88 87 4437 7076 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross515 : crossing 5912 116 116 3999 7740 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross516 : crossing 6026 120 120 4619 8968 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross517 : crossing 5662 106 106 2589 6646 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross518 : crossing 6154 98 97 4163 8072 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross519 : crossing 6066 114 114 4043 8860 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross520 : crossing 5964 118 118 4305 9526 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross521 : crossing 5318 81 81 4878 1993 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross522 : crossing 4866 81 81 4716 1993 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross523 : crossing 3897 81 81 3504 1591 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross524 : crossing 2998 70 70 2740 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross525 : crossing 15851 297 296 23967 19262 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross526 : crossing 3049 70 70 2320 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross527 : crossing 2899 70 70 2180 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross528 : crossing 3565 70 70 2040 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross529 : crossing 2863 70 70 1900 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross530 : crossing 3001 70 70 1760 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross531 : crossing 2863 70 70 1620 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross532 : crossing 5097 70 70 1620 1511 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross533 : crossing 2872 70 70 1340 1371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross534 : crossing 3264 70 70 1340 1511 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross535 : crossing 3252 70 70 1340 1651 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross536 : crossing 5781 83 83 1766 2295 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross537 : crossing 3096 74 74 1420 2043 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross538 : crossing 7033 81 81 1803 2644 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross539 : crossing 4406 76 76 1688 2631 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross540 : crossing 3611 77 77 1480 2589 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross541 : crossing 6414 123 123 4733 6732 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross542 : crossing 4184 78 78 1500 2935 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross543 : crossing 4097 78 78 1500 3091 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross544 : crossing 13648 114 115 2759 5320 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross545 : crossing 5633 101 101 2462 4917 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross546 : crossing 5418 98 98 2387 4966 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross547 : crossing 5553 104 104 2537 5480 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross548 : crossing 5626 106 106 2587 5798 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross549 : crossing 6278 129 129 5484 9643 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross550 : crossing 5990 120 120 4377 8488 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross551 : crossing 6650 92 91 5745 9052 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross552 : crossing 6078 124 124 5021 9764 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross553 : crossing 5738 112 112 2961 7472 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross554 : crossing 6212 98 97 4359 8464 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross555 : crossing 5897 118 118 3831 9054 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross556 : crossing 5536 83 83 5164 2043 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross557 : crossing 8756 116 116 11883 7972 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross558 : crossing 10202 95 95 5338 2331 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross559 : crossing 10029 138 138 6779 2672 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross560 : crossing 9135 98 98 4642 1931 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross561 : crossing 3700 79 79 3572 1551 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross562 : crossing 7086 79 79 3414 1551 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross563 : crossing 5180 80 80 3298 1571 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross564 : crossing 14938 151 150 6390 3723 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross565 : crossing 11972 137 136 39094 37495 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross566 : crossing 18034 133 132 41678 40655 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross567 : crossing 3221 75 75 1888 1471 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross568 : crossing 18264 129 128 68419 67940 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross569 : crossing 3657 79 79 1676 1551 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross570 : crossing 3192 76 76 1458 1491 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross571 : crossing 3759 78 78 1498 1843 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross572 : crossing 3682 78 78 1498 1999 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross573 : crossing 11068 92 92 2420 3189 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross574 : crossing 4131 80 80 1538 2371 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross575 : crossing 10214 117 117 8128 10033 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross576 : crossing 4087 80 80 1538 3011 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross577 : crossing 11618 114 115 2189 4522 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross578 : crossing 5350 98 98 2385 4770 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross579 : crossing 5755 111 111 2710 5629 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross580 : crossing 5454 102 102 2485 5374 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross581 : crossing 5604 108 108 2635 5908 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross582 : crossing 5662 110 110 2685 6238 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross583 : crossing 6332 90 89 3999 7058 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross584 : crossing 6026 124 124 4771 9268 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross585 : crossing 6726 92 91 5929 9420 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross586 : crossing 6154 94 93 3991 7744 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross587 : crossing 5796 116 116 3299 8204 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross588 : crossing 7027 98 97 5633 9934 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross589 : crossing 5322 100 100 6633 2468 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross590 : crossing 9797 162 161 29520 23115 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross591 : crossing 5415 92 92 5354 2261 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross592 : crossing 4877 85 85 4778 2093 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross593 : crossing 3605 80 80 3936 1571 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross594 : crossing 24566 235 236 10604 4503 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross595 : crossing 13775 76 77 3295 1482 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross596 : crossing 3109 78 78 3212 1531 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross597 : crossing 3364 82 82 3216 1611 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross598 : crossing 3919 81 81 3014 1591 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross599 : crossing 3773 81 81 2852 1591 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross600 : crossing 3931 81 81 2690 1591 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross601 : crossing 3618 80 80 2496 1571 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross602 : crossing 3873 81 81 2366 1591 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross603 : crossing 3852 81 81 2204 1591 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross604 : crossing 7352 91 91 2302 1791 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross605 : crossing 8607 114 113 2654 2237 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross606 : crossing 4001 81 81 1718 1591 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross607 : crossing 5886 126 126 4847 4882 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross608 : crossing 4001 81 81 1556 1915 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross609 : crossing 7865 99 100 2099 2734 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross610 : crossing 11366 92 92 6642 7597 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross611 : crossing 6427 82 82 1822 2841 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross612 : crossing 4830 99 99 1916 3337 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross613 : crossing 4916 82 82 1658 3005 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross614 : crossing 4046 82 82 1576 3251 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross615 : crossing 5481 106 106 2583 5162 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross616 : crossing 5633 105 105 2558 5323 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross617 : crossing 5815 115 115 2808 6063 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross618 : crossing 5750 108 108 2633 5908 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross619 : crossing 5662 112 112 2733 6352 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross620 : crossing 6126 88 87 3733 6900 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross621 : crossing 6784 92 91 6113 9788 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross622 : crossing 6212 94 93 4179 8120 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross623 : crossing 6611 97 96 4023 8282 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross624 : crossing 7326 162 161 14292 8211 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross625 : crossing 5263 87 87 5064 2143 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross626 : crossing 5010 87 87 4890 2143 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross627 : crossing 4894 87 87 4716 2143 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross628 : crossing 5014 84 84 3798 1651 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross629 : crossing 3240 80 80 3454 1571 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross630 : crossing 8535 83 83 3420 1631 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross631 : crossing 3462 82 82 3214 1611 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross632 : crossing 3284 80 80 2974 1571 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross633 : crossing 7665 83 83 2922 1631 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross634 : crossing 15593 148 147 5086 3065 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross635 : crossing 4176 84 84 2622 1651 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross636 : crossing 4242 85 85 2736 1923 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross637 : crossing 9351 114 114 3095 2220 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross638 : crossing 3284 80 80 1774 1651 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross639 : crossing 20100 137 137 18103 18140 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross640 : crossing 6753 87 87 1932 2143 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross641 : crossing 4378 84 84 1866 2407 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross642 : crossing 13645 111 112 3691 4624 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross643 : crossing 17182 111 111 3242 4389 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross644 : crossing 5782 87 87 2106 3361 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross645 : crossing 4784 99 99 1914 3535 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross646 : crossing 5454 106 106 2581 4738 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross647 : crossing 5478 108 108 2631 5044 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross648 : crossing 10806 122 122 3713 6678 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross649 : crossing 5810 117 117 2856 5935 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross650 : crossing 5755 115 115 2806 6063 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross651 : crossing 5605 112 112 2731 6128 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross652 : crossing 5585 112 112 2731 6352 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross653 : crossing 5714 116 116 3063 7044 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross654 : crossing 5793 120 120 3411 7768 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross655 : crossing 6589 88 87 4261 7604 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross656 : crossing 6157 90 89 3819 7416 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross657 : crossing 7599 97 96 7709 11778 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross658 : crossing 7027 97 96 5575 9836 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross659 : crossing 9436 162 161 27252 21495 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross660 : crossing 5068 89 89 5180 2193 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross661 : crossing 16253 100 100 6329 3168 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross662 : crossing 4857 89 89 4646 2193 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross663 : crossing 10566 126 126 5687 2450 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross664 : crossing 5865 92 92 3980 1811 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross665 : crossing 12990 91 91 3754 1791 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross666 : crossing 8662 85 85 3332 1671 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross667 : crossing 29926 129 130 30741 28440 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross668 : crossing 4905 91 91 3208 1791 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross669 : crossing 4527 87 87 2890 1711 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross670 : crossing 4440 86 86 2684 1691 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross671 : crossing 18524 140 139 73396 72045 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross672 : crossing 5494 86 86 2598 1949 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross673 : crossing 9020 131 131 3424 2677 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross674 : crossing 4338 86 86 1996 1691 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross675 : crossing 8764 86 86 2168 2035 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross676 : crossing 4557 86 86 2082 2293 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross677 : crossing 5261 89 89 1976 2549 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross678 : crossing 5400 99 99 2404 3235 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross679 : crossing 6111 97 97 2346 3355 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross680 : crossing 6711 90 90 2178 3297 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross681 : crossing 6419 90 90 2178 3477 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross682 : crossing 5963 125 125 3804 6343 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross683 : crossing 5530 112 112 2729 5232 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross684 : crossing 5536 112 112 2729 5456 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross685 : crossing 5637 116 116 2829 5884 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross686 : crossing 5864 121 121 3196 6623 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross687 : crossing 5815 119 119 2904 6513 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross688 : crossing 5656 116 116 2829 6580 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross689 : crossing 5914 123 123 3496 7717 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross690 : crossing 5790 122 122 3467 7898 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross691 : crossing 6122 131 131 4776 9793 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross692 : crossing 6232 88 87 4085 7604 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross693 : crossing 6486 90 89 4539 8316 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross694 : crossing 7052 92 91 6941 10984 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross695 : crossing 7416 162 161 14454 9021 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross696 : crossing 6376 128 128 7223 3168 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross697 : crossing 4846 91 91 4932 2243 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross698 : crossing 6024 91 91 4750 2243 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross699 : crossing 6917 92 92 4434 2267 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross700 : crossing 5103 91 91 4204 2243 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross701 : crossing 5886 115 115 5102 2843 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross702 : crossing 7187 101 101 4462 2887 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross703 : crossing 4896 91 91 3476 2243 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross704 : crossing 4102 88 88 2746 1731 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross705 : crossing 5748 90 90 2630 1771 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross706 : crossing 6233 92 92 2506 1811 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross707 : crossing 6124 93 93 2348 1831 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross708 : crossing 7870 90 90 3258 2939 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross709 : crossing 4816 91 91 2384 2243 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross710 : crossing 5842 109 109 2652 2693 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross711 : crossing 5028 91 91 2202 2607 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross712 : crossing 5029 91 91 2202 2789 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross713 : crossing 5622 113 113 2752 3697 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross714 : crossing 6556 92 92 2226 3187 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross715 : crossing 6962 116 115 8620 10041 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross716 : crossing 10030 109 108 20965 23166 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross717 : crossing 6023 129 129 4184 7063 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross718 : crossing 5588 116 116 2827 5652 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross719 : crossing 6351 128 128 4023 7392 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross720 : crossing 5966 127 127 3864 7461 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross721 : crossing 5658 118 118 2877 6458 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross722 : crossing 5605 116 116 2827 6580 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross723 : crossing 5714 120 120 3167 7288 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross724 : crossing 5968 127 127 3864 8477 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross725 : crossing 5848 126 126 3833 8662 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross726 : crossing 6176 91 90 3497 7138 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross727 : crossing 6296 88 87 4261 7956 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross728 : crossing 6540 90 89 4719 8676 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross729 : crossing 7966 166 165 18628 12731 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross730 : crossing 11798 164 163 42676 37177 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross731 : crossing 5113 93 93 5040 2293 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross732 : crossing 26562 267 267 15019 7586 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross733 : crossing 8780 156 155 22500 18513 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross734 : crossing 6332 146 146 7371 4202 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross735 : crossing 6064 135 135 6000 3343 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross736 : crossing 27915 123 124 6420 4231 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross737 : crossing 7972 105 105 5793 4366 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross738 : crossing 6011 94 94 3402 2317 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross739 : crossing 9048 132 131 23524 22257 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross740 : crossing 5506 114 114 3687 2818 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross741 : crossing 12568 130 130 3695 3218 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross742 : crossing 5030 93 93 2250 2479 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross743 : crossing 5029 93 93 2250 2665 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross744 : crossing 5411 93 93 2250 2851 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross745 : crossing 7715 95 95 2679 3482 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross746 : crossing 6536 120 119 6996 8229 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross747 : crossing 7843 121 120 12381 13864 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross748 : crossing 12882 117 116 34671 36570 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross749 : crossing 7898 110 109 12136 14359 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross750 : crossing 12469 108 107 30924 33321 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross751 : crossing 5813 126 126 3831 6898 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross752 : crossing 6403 132 132 4413 7888 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross753 : crossing 5804 125 125 3425 6968 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross754 : crossing 6020 131 131 4248 8221 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross755 : crossing 13412 124 124 4141 8152 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross756 : crossing 5656 120 120 2925 7048 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross757 : crossing 5766 124 124 3521 8028 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross758 : crossing 5762 124 124 3521 8276 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross759 : crossing 6663 100 99 4346 8349 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross760 : crossing 5970 88 87 3204 6901 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross761 : crossing 6338 88 87 4437 8308 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross762 : crossing 6803 163 162 10145 5654 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross763 : crossing 23666 415 414 21043 10324 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross764 : crossing 11408 154 153 28064 24743 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross765 : crossing 19562 152 151 84852 81877 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross766 : crossing 17760 119 120 35729 33854 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross767 : crossing 15630 155 154 34605 32494 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross768 : crossing 5867 127 127 4622 3143 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross769 : crossing 5568 119 119 4088 2943 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross770 : crossing 5605 120 120 3883 2968 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross771 : crossing 5605 120 120 3643 2968 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross772 : crossing 5604 120 120 3403 2968 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross773 : crossing 5610 120 120 3163 2968 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross774 : crossing 5610 120 120 2923 2968 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross775 : crossing 5689 124 124 3023 3564 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross776 : crossing 6614 120 119 7236 8709 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross777 : crossing 7633 118 117 11836 13519 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross778 : crossing 7093 116 115 9084 10969 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross779 : crossing 13004 112 111 34308 36573 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross780 : crossing 7950 110 109 12356 14799 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross781 : crossing 8560 108 107 14400 17013 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross782 : crossing 5864 130 130 4213 7638 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross783 : crossing 5856 129 129 3793 7450 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross784 : crossing 5704 124 124 3271 7036 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross785 : crossing 5814 128 128 3891 8032 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross786 : crossing 5764 126 126 3577 7906 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross787 : crossing 5714 124 124 3271 7780 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross788 : crossing 5842 130 130 3953 8938 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross789 : crossing 6155 128 128 4403 9568 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross790 : crossing 6116 90 89 3546 7329 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross791 : crossing 6884 88 87 3732 7605 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross792 : crossing 6127 139 139 7288 3443 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross793 : crossing 6472 156 156 8501 5740 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross794 : crossing 7014 148 147 11284 9273 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross795 : crossing 5652 124 124 4261 3068 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross796 : crossing 5658 124 124 4013 3068 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross797 : crossing 5678 124 124 3765 3068 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross798 : crossing 5656 124 124 3517 3068 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross799 : crossing 5662 124 124 3269 3068 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross800 : crossing 5662 124 124 3021 3068 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross801 : crossing 5686 126 126 3071 3370 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross802 : crossing 6018 135 135 4376 5233 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross803 : crossing 10955 127 126 28233 29540 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross804 : crossing 6650 120 119 7476 9189 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross805 : crossing 7684 118 117 12072 13991 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross806 : crossing 7422 119 118 10273 12444 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross807 : crossing 8026 110 109 12576 15239 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross808 : crossing 8460 108 107 14292 17121 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross809 : crossing 5922 134 134 4611 8410 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross810 : crossing 5756 128 128 3633 7520 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross811 : crossing 5782 128 128 3633 7776 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross812 : crossing 6690 134 134 4879 9482 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross813 : crossing 5828 131 131 3982 8745 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross814 : crossing 5766 128 128 3633 8544 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross815 : crossing 5900 134 134 4343 9750 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross816 : crossing 5868 92 91 2980 6849 = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cross817 : crossing 6016 90 89 3456 7419 = true := by decide +kernel
end PackedAnt

namespace PackedAnt
theorem h0 : Hit 1 (-38) := verified 1 (-38) 11119 97 97 6035 2350 (by decide +kernel) cross0
theorem h1 : Hit 1 (-36) := verified 1 (-36) 7990 63 63 3800 1533 (by decide +kernel) cross1
theorem h2 : Hit 1 (-34) := verified 1 (-34) 5914 62 62 3625 1518 (by decide +kernel) cross2
theorem h3 : Hit 1 (-32) := verified 1 (-32) 2787 40 40 2050 771 (by decide +kernel) cross3
theorem h4 : Hit 1 (-30) := verified 1 (-30) 4573 56 56 3047 1368 (by decide +kernel) cross4
theorem h5 : Hit 1 (-26) := verified 1 (-26) 6246 82 83 12262 10105 (by decide +kernel) cross5
theorem h6 : Hit 1 (-24) := verified 1 (-24) 2156 37 37 1268 381 (by decide +kernel) cross6
theorem h7 : Hit 1 (-22) := verified 1 (-22) 1494 33 33 1033 308 (by decide +kernel) cross7
theorem h8 : Hit 1 (-20) := verified 1 (-20) 19320 117 118 6162 3803 (by decide +kernel) cross8
theorem h9 : Hit 1 (-18) := verified 1 (-18) 2722 37 37 1122 457 (by decide +kernel) cross9
theorem h10 : Hit 1 (-16) := verified 1 (-16) 2561 43 43 1484 797 (by decide +kernel) cross10
theorem h11 : Hit 1 (-14) := verified 1 (-14) 590 25 25 560 211 (by decide +kernel) cross11
theorem h12 : Hit 1 (-12) := verified 1 (-12) 200 18 18 368 153 (by decide +kernel) cross12
theorem h13 : Hit 1 (-10) := verified 1 (-10) 194 20 20 368 169 (by decide +kernel) cross13
theorem h14 : Hit 1 (-8) := verified 1 (-8) 223 18 18 280 137 (by decide +kernel) cross14
theorem h15 : Hit 1 (-6) := verified 1 (-6) 79 14 14 174 91 (by decide +kernel) cross15
theorem h16 : Hit 1 (-4) := verified 1 (-4) 40 11 11 126 83 (by decide +kernel) cross16
theorem h17 : Hit 1 (-2) := verified 1 (-2) 5 9 9 49 32 (by decide +kernel) cross17
theorem h18 : Hit 1 (0) := verified 1 (0) 3 8 8 26 27 (by decide +kernel) cross18
theorem h19 : Hit 1 (2) := verified 1 (2) 35 13 13 86 113 (by decide +kernel) cross19
theorem h20 : Hit 1 (6) := verified 1 (6) 57 13 13 83 162 (by decide +kernel) cross20
theorem h21 : Hit 1 (8) := verified 1 (8) 47 12 12 77 174 (by decide +kernel) cross21
theorem h22 : Hit 1 (10) := verified 1 (10) 1770 35 35 438 789 (by decide +kernel) cross22
theorem h23 : Hit 1 (12) := verified 1 (12) 1178 35 35 299 720 (by decide +kernel) cross23
theorem h24 : Hit 1 (14) := verified 1 (14) 794 27 27 416 795 (by decide +kernel) cross24
theorem h25 : Hit 1 (16) := verified 1 (16) 888 30 30 250 731 (by decide +kernel) cross25
theorem h26 : Hit 1 (22) := verified 1 (22) 3074 46 46 564 1577 (by decide +kernel) cross26
theorem h27 : Hit 1 (24) := verified 1 (24) 2512 38 38 390 1303 (by decide +kernel) cross27
theorem h28 : Hit 1 (26) := verified 1 (26) 2349 37 37 528 1491 (by decide +kernel) cross28
theorem h29 : Hit 1 (28) := verified 1 (28) 6050 49 49 1193 2566 (by decide +kernel) cross29
theorem h30 : Hit 1 (30) := verified 1 (30) 3690 47 47 1143 2554 (by decide +kernel) cross30
theorem h31 : Hit 1 (36) := verified 1 (36) 17673 119 120 4566 8887 (by decide +kernel) cross31
theorem h32 : Hit 3 (-36) := verified 3 (-36) 8070 129 128 11649 7044 (by decide +kernel) cross32
theorem h33 : Hit 3 (-34) := verified 3 (-34) 6269 89 89 6106 3083 (by decide +kernel) cross33
theorem h34 : Hit 3 (-32) := verified 3 (-32) 8246 62 62 3190 1209 (by decide +kernel) cross34
theorem h35 : Hit 3 (-30) := verified 3 (-30) 2686 41 41 2019 792 (by decide +kernel) cross35
theorem h36 : Hit 3 (-28) := verified 3 (-28) 3973 53 53 2774 1293 (by decide +kernel) cross36
theorem h37 : Hit 3 (-26) := verified 3 (-26) 8634 86 87 13636 11377 (by decide +kernel) cross37
theorem h38 : Hit 3 (-24) := verified 3 (-24) 4861 79 79 3651 1758 (by decide +kernel) cross38
theorem h39 : Hit 3 (-22) := verified 3 (-22) 1481 35 35 1095 328 (by decide +kernel) cross39
theorem h40 : Hit 3 (-20) := verified 3 (-20) 1976 52 52 1518 481 (by decide +kernel) cross40
theorem h41 : Hit 3 (-18) := verified 3 (-18) 1173 40 40 1050 333 (by decide +kernel) cross41
theorem h42 : Hit 3 (-16) := verified 3 (-16) 829 32 32 778 269 (by decide +kernel) cross42
theorem h43 : Hit 3 (-14) := verified 3 (-14) 1027 27 27 604 229 (by decide +kernel) cross43
theorem h44 : Hit 3 (-12) := verified 3 (-12) 2555 111 111 9968 8639 (by decide +kernel) cross44
theorem h45 : Hit 3 (-10) := verified 3 (-10) 244 21 21 385 178 (by decide +kernel) cross45
theorem h46 : Hit 3 (-8) := verified 3 (-8) 90 17 17 244 111 (by decide +kernel) cross46
theorem h47 : Hit 3 (-6) := verified 3 (-6) 68 16 16 199 106 (by decide +kernel) cross47
theorem h48 : Hit 3 (-4) := verified 3 (-4) 60 15 15 156 99 (by decide +kernel) cross48
theorem h49 : Hit 3 (-2) := verified 3 (-2) 590 28 28 372 319 (by decide +kernel) cross49
theorem h50 : Hit 3 (0) := verified 3 (0) 7 11 11 48 51 (by decide +kernel) cross50
theorem h51 : Hit 3 (2) := verified 3 (2) 119 18 18 167 206 (by decide +kernel) cross51
theorem h52 : Hit 3 (4) := verified 3 (4) 77 14 14 89 148 (by decide +kernel) cross52
theorem h53 : Hit 3 (6) := verified 3 (6) 82 16 16 103 202 (by decide +kernel) cross53
theorem h54 : Hit 3 (8) := verified 3 (8) 493 25 25 362 565 (by decide +kernel) cross54
theorem h55 : Hit 3 (10) := verified 3 (10) 121 17 17 143 316 (by decide +kernel) cross55
theorem h56 : Hit 3 (12) := verified 3 (12) 758 30 30 403 766 (by decide +kernel) cross56
theorem h57 : Hit 3 (14) := verified 3 (14) 1786 39 39 324 873 (by decide +kernel) cross57
theorem h58 : Hit 3 (16) := verified 3 (16) 1635 36 36 374 953 (by decide +kernel) cross58
theorem h59 : Hit 3 (18) := verified 3 (18) 12257 126 127 4332 6621 (by decide +kernel) cross59
theorem h60 : Hit 3 (22) := verified 3 (22) 1415 35 35 325 1098 (by decide +kernel) cross60
theorem h61 : Hit 3 (24) := verified 3 (24) 7251 123 123 10165 13120 (by decide +kernel) cross61
theorem h62 : Hit 3 (26) := verified 3 (26) 7529 95 94 17239 19686 (by decide +kernel) cross62
theorem h63 : Hit 3 (28) := verified 3 (28) 2357 37 37 528 1567 (by decide +kernel) cross63
theorem h64 : Hit 3 (30) := verified 3 (30) 6821 103 103 2325 5418 (by decide +kernel) cross64
theorem h65 : Hit 3 (32) := verified 3 (32) 5133 53 53 1290 2989 (by decide +kernel) cross65
theorem h66 : Hit 3 (34) := verified 3 (34) 7265 63 63 1538 3683 (by decide +kernel) cross66
theorem h67 : Hit 5 (-40) := verified 5 (-40) 6418 112 112 7243 2768 (by decide +kernel) cross67
theorem h68 : Hit 5 (-38) := verified 5 (-38) 9215 71 71 4917 2224 (by decide +kernel) cross68
theorem h69 : Hit 5 (-36) := verified 5 (-36) 6861 62 62 3738 1511 (by decide +kernel) cross69
theorem h70 : Hit 5 (-34) := verified 5 (-34) 12376 59 59 3560 1559 (by decide +kernel) cross70
theorem h71 : Hit 5 (-32) := verified 5 (-32) 8246 64 64 3292 1249 (by decide +kernel) cross71
theorem h72 : Hit 5 (-30) := verified 5 (-30) 2845 44 44 2166 851 (by decide +kernel) cross72
theorem h73 : Hit 5 (-28) := verified 5 (-28) 6539 103 102 5376 2525 (by decide +kernel) cross73
theorem h74 : Hit 5 (-26) := verified 5 (-26) 2349 42 42 1690 603 (by decide +kernel) cross74
theorem h75 : Hit 5 (-24) := verified 5 (-24) 2342 42 42 1606 603 (by decide +kernel) cross75
theorem h76 : Hit 5 (-22) := verified 5 (-22) 1975 44 44 1374 411 (by decide +kernel) cross76
theorem h77 : Hit 5 (-20) := verified 5 (-20) 2174 62 62 1932 697 (by decide +kernel) cross77
theorem h78 : Hit 5 (-18) := verified 5 (-18) 8267 60 60 2239 1164 (by decide +kernel) cross78
theorem h79 : Hit 5 (-16) := verified 5 (-16) 1375 41 41 998 347 (by decide +kernel) cross79
theorem h80 : Hit 5 (-14) := verified 5 (-14) 465 26 26 582 223 (by decide +kernel) cross80
theorem h81 : Hit 5 (-12) := verified 5 (-12) 787 29 29 678 335 (by decide +kernel) cross81
theorem h82 : Hit 5 (-10) := verified 5 (-10) 357 24 24 487 252 (by decide +kernel) cross82
theorem h83 : Hit 5 (-8) := verified 5 (-8) 699 31 31 689 446 (by decide +kernel) cross83
theorem h84 : Hit 5 (-6) := verified 5 (-6) 404 25 25 335 190 (by decide +kernel) cross84
theorem h85 : Hit 5 (-4) := verified 5 (-4) 108 18 18 187 120 (by decide +kernel) cross85
theorem h86 : Hit 5 (-2) := verified 5 (-2) 270 23 23 309 268 (by decide +kernel) cross86
theorem h87 : Hit 5 (0) := verified 5 (0) 493 30 30 524 529 (by decide +kernel) cross87
theorem h88 : Hit 5 (2) := verified 5 (2) 73 16 16 101 138 (by decide +kernel) cross88
theorem h89 : Hit 5 (4) := verified 5 (4) 150 18 18 114 191 (by decide +kernel) cross89
theorem h90 : Hit 5 (6) := verified 5 (6) 149 21 21 175 306 (by decide +kernel) cross90
theorem h91 : Hit 5 (8) := verified 5 (8) 116 19 19 159 316 (by decide +kernel) cross91
theorem h92 : Hit 5 (10) := verified 5 (10) 451 23 23 191 426 (by decide +kernel) cross92
theorem h93 : Hit 5 (12) := verified 5 (12) 230 21 21 175 432 (by decide +kernel) cross93
theorem h94 : Hit 5 (14) := verified 5 (14) 644 29 29 242 653 (by decide +kernel) cross94
theorem h95 : Hit 5 (16) := verified 5 (16) 743 30 30 250 735 (by decide +kernel) cross95
theorem h96 : Hit 5 (18) := verified 5 (18) 839 34 34 282 899 (by decide +kernel) cross96
theorem h97 : Hit 5 (20) := verified 5 (20) 1495 40 40 330 1135 (by decide +kernel) cross97
theorem h98 : Hit 5 (22) := verified 5 (22) 1564 37 37 380 1199 (by decide +kernel) cross98
theorem h99 : Hit 5 (24) := verified 5 (24) 2348 47 47 480 1613 (by decide +kernel) cross99
theorem h100 : Hit 5 (26) := verified 5 (26) 2681 39 39 790 1809 (by decide +kernel) cross100
theorem h101 : Hit 5 (28) := verified 5 (28) 2347 39 39 556 1653 (by decide +kernel) cross101
theorem h102 : Hit 5 (30) := verified 5 (30) 3758 44 44 1068 2393 (by decide +kernel) cross102
theorem h103 : Hit 5 (32) := verified 5 (32) 15714 115 116 48105 51822 (by decide +kernel) cross103
theorem h104 : Hit 5 (34) := verified 5 (34) 6064 93 93 2288 5455 (by decide +kernel) cross104
theorem h105 : Hit 5 (36) := verified 5 (36) 9912 118 117 17649 21866 (by decide +kernel) cross105
theorem h106 : Hit 7 (-42) := verified 7 (-42) 6504 116 116 7733 2868 (by decide +kernel) cross106
theorem h107 : Hit 7 (-36) := verified 7 (-36) 9530 61 61 3924 1735 (by decide +kernel) cross107
theorem h108 : Hit 7 (-34) := verified 7 (-34) 4239 54 54 2880 1051 (by decide +kernel) cross108
theorem h109 : Hit 7 (-32) := verified 7 (-32) 2739 46 46 2356 891 (by decide +kernel) cross109
theorem h110 : Hit 7 (-28) := verified 7 (-28) 2670 45 45 2125 872 (by decide +kernel) cross110
theorem h111 : Hit 7 (-26) := verified 7 (-26) 2391 44 44 1770 633 (by decide +kernel) cross111
theorem h112 : Hit 7 (-24) := verified 7 (-24) 6998 60 60 2606 1173 (by decide +kernel) cross112
theorem h113 : Hit 7 (-22) := verified 7 (-22) 1932 39 39 1219 368 (by decide +kernel) cross113
theorem h114 : Hit 7 (-20) := verified 7 (-20) 1568 38 38 1076 323 (by decide +kernel) cross114
theorem h115 : Hit 7 (-18) := verified 7 (-18) 3413 65 66 7376 6195 (by decide +kernel) cross115
theorem h116 : Hit 7 (-16) := verified 7 (-16) 4225 57 57 2012 1107 (by decide +kernel) cross116
theorem h117 : Hit 7 (-14) := verified 7 (-14) 838 36 36 802 305 (by decide +kernel) cross117
theorem h118 : Hit 7 (-12) := verified 7 (-12) 223 24 24 488 207 (by decide +kernel) cross118
theorem h119 : Hit 7 (-10) := verified 7 (-10) 238 24 24 440 207 (by decide +kernel) cross119
theorem h120 : Hit 7 (-8) := verified 7 (-8) 706 30 30 728 495 (by decide +kernel) cross120
theorem h121 : Hit 7 (-6) := verified 7 (-6) 384 25 25 359 216 (by decide +kernel) cross121
theorem h122 : Hit 7 (-4) := verified 7 (-4) 86 20 20 206 133 (by decide +kernel) cross122
theorem h123 : Hit 7 (-2) := verified 7 (-2) 842 44 44 495 414 (by decide +kernel) cross123
theorem h124 : Hit 7 (0) := verified 7 (0) 101 22 22 161 168 (by decide +kernel) cross124
theorem h125 : Hit 7 (2) := verified 7 (2) 766 34 34 385 460 (by decide +kernel) cross125
theorem h126 : Hit 7 (4) := verified 7 (4) 111 21 21 154 245 (by decide +kernel) cross126
theorem h127 : Hit 7 (6) := verified 7 (6) 114 21 21 175 308 (by decide +kernel) cross127
theorem h128 : Hit 7 (8) := verified 7 (8) 706 35 35 469 756 (by decide +kernel) cross128
theorem h129 : Hit 7 (10) := verified 7 (10) 162 23 23 191 428 (by decide +kernel) cross129
theorem h130 : Hit 7 (12) := verified 7 (12) 328 26 26 216 535 (by decide +kernel) cross130
theorem h131 : Hit 7 (14) := verified 7 (14) 878 29 29 472 885 (by decide +kernel) cross131
theorem h132 : Hit 7 (16) := verified 7 (16) 694 34 34 282 833 (by decide +kernel) cross132
theorem h133 : Hit 7 (18) := verified 7 (18) 819 37 37 306 979 (by decide +kernel) cross133
theorem h134 : Hit 7 (20) := verified 7 (20) 1722 39 39 361 1148 (by decide +kernel) cross134
theorem h135 : Hit 7 (22) := verified 7 (22) 2584 49 49 500 1585 (by decide +kernel) cross135
theorem h136 : Hit 7 (24) := verified 7 (24) 7780 92 93 14099 16338 (by decide +kernel) cross136
theorem h137 : Hit 7 (26) := verified 7 (26) 2381 41 41 584 1657 (by decide +kernel) cross137
theorem h138 : Hit 7 (28) := verified 7 (28) 9317 88 89 9519 12018 (by decide +kernel) cross138
theorem h139 : Hit 7 (30) := verified 7 (30) 6315 48 48 1214 2661 (by decide +kernel) cross139
theorem h140 : Hit 7 (32) := verified 7 (32) 5604 73 73 1785 4128 (by decide +kernel) cross140
theorem h141 : Hit 9 (-38) := verified 9 (-38) 5519 80 80 4999 1968 (by decide +kernel) cross141
theorem h142 : Hit 9 (-36) := verified 9 (-36) 8519 72 72 4338 1755 (by decide +kernel) cross142
theorem h143 : Hit 9 (-34) := verified 9 (-34) 7569 70 70 3946 1575 (by decide +kernel) cross143
theorem h144 : Hit 9 (-32) := verified 9 (-32) 5009 66 66 4366 2263 (by decide +kernel) cross144
theorem h145 : Hit 9 (-30) := verified 9 (-30) 3090 52 52 2562 1011 (by decide +kernel) cross145
theorem h146 : Hit 9 (-28) := verified 9 (-28) 6180 107 106 5584 2625 (by decide +kernel) cross146
theorem h147 : Hit 9 (-26) := verified 9 (-26) 3561 52 52 2354 1011 (by decide +kernel) cross147
theorem h148 : Hit 9 (-24) := verified 9 (-24) 2344 46 46 1758 663 (by decide +kernel) cross148
theorem h149 : Hit 9 (-22) := verified 9 (-22) 1758 45 45 1405 424 (by decide +kernel) cross149
theorem h150 : Hit 9 (-20) := verified 9 (-20) 4975 69 69 2290 919 (by decide +kernel) cross150
theorem h151 : Hit 9 (-16) := verified 9 (-16) 1063 38 38 922 323 (by decide +kernel) cross151
theorem h152 : Hit 9 (-14) := verified 9 (-14) 457 30 30 670 259 (by decide +kernel) cross152
theorem h153 : Hit 9 (-12) := verified 9 (-12) 678 34 34 691 292 (by decide +kernel) cross153
theorem h154 : Hit 9 (-10) := verified 9 (-10) 598 32 32 587 276 (by decide +kernel) cross154
theorem h155 : Hit 9 (-8) := verified 9 (-8) 196 26 26 424 225 (by decide +kernel) cross155
theorem h156 : Hit 9 (-6) := verified 9 (-6) 1132 37 37 716 503 (by decide +kernel) cross156
theorem h157 : Hit 9 (-2) := verified 9 (-2) 152 25 25 257 216 (by decide +kernel) cross157
theorem h158 : Hit 9 (0) := verified 9 (0) 224 25 25 307 316 (by decide +kernel) cross158
theorem h159 : Hit 9 (4) := verified 9 (4) 853 33 33 338 479 (by decide +kernel) cross159
theorem h160 : Hit 9 (6) := verified 9 (6) 7159 68 69 1400 1823 (by decide +kernel) cross160
theorem h161 : Hit 9 (8) := verified 9 (8) 162 25 25 207 416 (by decide +kernel) cross161
theorem h162 : Hit 9 (10) := verified 9 (10) 1055 35 35 291 650 (by decide +kernel) cross162
theorem h163 : Hit 9 (12) := verified 9 (12) 3655 54 54 1049 1706 (by decide +kernel) cross163
theorem h164 : Hit 9 (14) := verified 9 (14) 1079 37 37 347 874 (by decide +kernel) cross164
theorem h165 : Hit 9 (16) := verified 9 (16) 2754 36 36 586 1171 (by decide +kernel) cross165
theorem h166 : Hit 9 (18) := verified 9 (18) 922 38 38 314 1007 (by decide +kernel) cross166
theorem h167 : Hit 9 (22) := verified 9 (22) 6523 66 66 1282 2743 (by decide +kernel) cross167
theorem h168 : Hit 9 (24) := verified 9 (24) 2356 43 43 612 1653 (by decide +kernel) cross168
theorem h169 : Hit 9 (26) := verified 9 (26) 5962 104 104 2506 5219 (by decide +kernel) cross169
theorem h170 : Hit 9 (28) := verified 9 (28) 7845 78 77 9165 11330 (by decide +kernel) cross170
theorem h171 : Hit 9 (30) := verified 9 (30) 4238 56 56 1082 2771 (by decide +kernel) cross171
theorem h172 : Hit 9 (32) := verified 9 (32) 5881 86 86 2109 4870 (by decide +kernel) cross172
theorem h173 : Hit 11 (-42) := verified 11 (-42) 6411 118 118 7863 2918 (by decide +kernel) cross173
theorem h174 : Hit 11 (-40) := verified 11 (-40) 8012 138 137 15768 10299 (by decide +kernel) cross174
theorem h175 : Hit 11 (-38) := verified 11 (-38) 7343 79 79 4916 1925 (by decide +kernel) cross175
theorem h176 : Hit 11 (-36) := verified 11 (-36) 13033 77 77 4654 1893 (by decide +kernel) cross176
theorem h177 : Hit 11 (-34) := verified 11 (-34) 9963 97 98 5483 2162 (by decide +kernel) cross177
theorem h178 : Hit 11 (-32) := verified 11 (-32) 3353 60 60 3250 1341 (by decide +kernel) cross178
theorem h179 : Hit 11 (-30) := verified 11 (-30) 3029 54 54 2660 1051 (by decide +kernel) cross179
theorem h180 : Hit 11 (-28) := verified 11 (-28) 10635 130 129 6801 3200 (by decide +kernel) cross180
theorem h181 : Hit 11 (-26) := verified 11 (-26) 3135 53 53 2398 1031 (by decide +kernel) cross181
theorem h182 : Hit 11 (-24) := verified 11 (-24) 2588 48 48 1930 789 (by decide +kernel) cross182
theorem h183 : Hit 11 (-22) := verified 11 (-22) 1999 43 43 1343 408 (by decide +kernel) cross183
theorem h184 : Hit 11 (-20) := verified 11 (-20) 2086 56 56 1637 528 (by decide +kernel) cross184
theorem h185 : Hit 11 (-18) := verified 11 (-18) 5871 68 68 2065 852 (by decide +kernel) cross185
theorem h186 : Hit 11 (-16) := verified 11 (-16) 3603 48 48 1691 934 (by decide +kernel) cross186
theorem h187 : Hit 11 (-14) := verified 11 (-14) 831 40 40 890 341 (by decide +kernel) cross187
theorem h188 : Hit 11 (-12) := verified 11 (-12) 2107 47 47 1094 541 (by decide +kernel) cross188
theorem h189 : Hit 11 (-10) := verified 11 (-10) 399 32 32 586 277 (by decide +kernel) cross189
theorem h190 : Hit 11 (-8) := verified 11 (-8) 238 28 28 456 243 (by decide +kernel) cross190
theorem h191 : Hit 11 (-6) := verified 11 (-6) 624 33 33 472 285 (by decide +kernel) cross191
theorem h192 : Hit 11 (-4) := verified 11 (-4) 875 34 34 620 495 (by decide +kernel) cross192
theorem h193 : Hit 11 (-2) := verified 11 (-2) 433 30 30 308 259 (by decide +kernel) cross193
theorem h194 : Hit 11 (0) := verified 11 (0) 145 27 27 223 234 (by decide +kernel) cross194
theorem h195 : Hit 11 (2) := verified 11 (2) 4882 73 73 920 1077 (by decide +kernel) cross195
theorem h196 : Hit 11 (4) := verified 11 (4) 4962 73 73 1637 1940 (by decide +kernel) cross196
theorem h197 : Hit 11 (6) := verified 11 (6) 277 29 29 240 425 (by decide +kernel) cross197
theorem h198 : Hit 11 (8) := verified 11 (8) 572 35 35 290 581 (by decide +kernel) cross198
theorem h199 : Hit 11 (10) := verified 11 (10) 693 35 35 395 756 (by decide +kernel) cross199
theorem h200 : Hit 11 (12) := verified 11 (12) 644 35 35 290 721 (by decide +kernel) cross200
theorem h201 : Hit 11 (14) := verified 11 (14) 1788 43 43 835 1448 (by decide +kernel) cross201
theorem h202 : Hit 11 (16) := verified 11 (16) 3554 54 54 885 1760 (by decide +kernel) cross202
theorem h203 : Hit 11 (18) := verified 11 (18) 1345 44 44 406 1209 (by decide +kernel) cross203
theorem h204 : Hit 11 (20) := verified 11 (20) 9292 154 153 2423 5494 (by decide +kernel) cross204
theorem h205 : Hit 11 (22) := verified 11 (22) 1655 43 43 483 1440 (by decide +kernel) cross205
theorem h206 : Hit 11 (24) := verified 11 (24) 2687 45 45 865 1956 (by decide +kernel) cross206
theorem h207 : Hit 11 (26) := verified 11 (26) 2384 45 45 640 1821 (by decide +kernel) cross207
theorem h208 : Hit 11 (28) := verified 11 (28) 4856 56 56 1080 2659 (by decide +kernel) cross208
theorem h209 : Hit 11 (30) := verified 11 (30) 2747 46 46 884 2275 (by decide +kernel) cross209
theorem h210 : Hit 11 (32) := verified 11 (32) 5467 70 70 1707 3958 (by decide +kernel) cross210
theorem h211 : Hit 11 (34) := verified 11 (34) 20060 124 123 50665 54858 (by decide +kernel) cross211
theorem h212 : Hit 13 (-42) := verified 13 (-42) 6378 118 118 7861 2918 (by decide +kernel) cross212
theorem h213 : Hit 13 (-40) := verified 13 (-40) 5431 70 70 4498 1711 (by decide +kernel) cross213
theorem h214 : Hit 13 (-38) := verified 13 (-38) 6010 64 64 3986 1567 (by decide +kernel) cross214
theorem h215 : Hit 13 (-36) := verified 13 (-36) 35173 169 168 11034 4999 (by decide +kernel) cross215
theorem h216 : Hit 13 (-32) := verified 13 (-32) 2873 54 54 2926 1211 (by decide +kernel) cross216
theorem h217 : Hit 13 (-30) := verified 13 (-30) 7787 74 74 4093 1886 (by decide +kernel) cross217
theorem h218 : Hit 13 (-26) := verified 13 (-26) 13159 130 129 7451 4110 (by decide +kernel) cross218
theorem h219 : Hit 13 (-24) := verified 13 (-24) 8723 128 127 6185 3150 (by decide +kernel) cross219
theorem h220 : Hit 13 (-22) := verified 13 (-22) 4148 58 58 1875 612 (by decide +kernel) cross220
theorem h221 : Hit 13 (-20) := verified 13 (-20) 3693 59 59 1961 794 (by decide +kernel) cross221
theorem h222 : Hit 13 (-16) := verified 13 (-16) 3373 46 46 1621 898 (by decide +kernel) cross222
theorem h223 : Hit 13 (-14) := verified 13 (-14) 1225 42 42 934 359 (by decide +kernel) cross223
theorem h224 : Hit 13 (-12) := verified 13 (-12) 1824 65 65 1593 826 (by decide +kernel) cross224
theorem h225 : Hit 13 (-10) := verified 13 (-10) 729 37 37 676 319 (by decide +kernel) cross225
theorem h226 : Hit 13 (-8) := verified 13 (-8) 464 37 37 602 319 (by decide +kernel) cross226
theorem h227 : Hit 13 (-6) := verified 13 (-6) 826 39 39 559 338 (by decide +kernel) cross227
theorem h228 : Hit 13 (-4) := verified 13 (-4) 429 33 33 404 285 (by decide +kernel) cross228
theorem h229 : Hit 13 (-2) := verified 13 (-2) 669 35 35 360 303 (by decide +kernel) cross229
theorem h230 : Hit 13 (0) := verified 13 (0) 677 39 39 325 338 (by decide +kernel) cross230
theorem h231 : Hit 13 (2) := verified 13 (2) 410 32 32 264 341 (by decide +kernel) cross231
theorem h232 : Hit 13 (4) := verified 13 (4) 539 37 37 306 467 (by decide +kernel) cross232
theorem h233 : Hit 13 (6) := verified 13 (6) 348 32 32 264 469 (by decide +kernel) cross233
theorem h234 : Hit 13 (8) := verified 13 (8) 525 37 37 306 615 (by decide +kernel) cross234
theorem h235 : Hit 13 (10) := verified 13 (10) 879 37 37 306 689 (by decide +kernel) cross235
theorem h236 : Hit 13 (12) := verified 13 (12) 1030 44 44 408 949 (by decide +kernel) cross236
theorem h237 : Hit 13 (14) := verified 13 (14) 1164 54 54 888 1657 (by decide +kernel) cross237
theorem h238 : Hit 13 (16) := verified 13 (16) 959 43 43 354 1055 (by decide +kernel) cross238
theorem h239 : Hit 13 (18) := verified 13 (18) 1298 52 52 426 1375 (by decide +kernel) cross239
theorem h240 : Hit 13 (20) := verified 13 (20) 1534 45 45 415 1328 (by decide +kernel) cross240
theorem h241 : Hit 13 (22) := verified 13 (22) 12553 101 101 2269 4504 (by decide +kernel) cross241
theorem h242 : Hit 13 (24) := verified 13 (24) 2171 47 47 480 1621 (by decide +kernel) cross242
theorem h243 : Hit 13 (26) := verified 13 (26) 3924 48 48 922 2183 (by decide +kernel) cross243
theorem h244 : Hit 13 (28) := verified 13 (28) 4632 58 58 1118 2755 (by decide +kernel) cross244
theorem h245 : Hit 13 (32) := verified 13 (32) 6515 111 111 2841 6406 (by decide +kernel) cross245
theorem h246 : Hit 15 (-40) := verified 15 (-40) 8688 142 141 19916 14291 (by decide +kernel) cross246
theorem h247 : Hit 15 (-38) := verified 15 (-38) 12057 140 139 8988 3721 (by decide +kernel) cross247
theorem h248 : Hit 15 (-36) := verified 15 (-36) 5910 65 65 3596 1271 (by decide +kernel) cross248
theorem h249 : Hit 15 (-34) := verified 15 (-34) 15641 73 73 4329 1862 (by decide +kernel) cross249
theorem h250 : Hit 15 (-32) := verified 15 (-32) 2874 56 56 3034 1257 (by decide +kernel) cross250
theorem h251 : Hit 15 (-30) := verified 15 (-30) 5447 61 61 3006 1191 (by decide +kernel) cross251
theorem h252 : Hit 15 (-28) := verified 15 (-28) 13857 134 133 7009 3300 (by decide +kernel) cross252
theorem h253 : Hit 15 (-26) := verified 15 (-26) 8680 132 131 6641 3250 (by decide +kernel) cross253
theorem h254 : Hit 15 (-24) := verified 15 (-24) 8914 72 72 4489 2776 (by decide +kernel) cross254
theorem h255 : Hit 15 (-20) := verified 15 (-20) 1219 47 47 1373 448 (by decide +kernel) cross255
theorem h256 : Hit 15 (-18) := verified 15 (-18) 4307 60 60 2236 1171 (by decide +kernel) cross256
theorem h257 : Hit 15 (-16) := verified 15 (-16) 3366 51 51 1391 590 (by decide +kernel) cross257
theorem h258 : Hit 15 (-14) := verified 15 (-14) 7571 87 86 3077 1888 (by decide +kernel) cross258
theorem h259 : Hit 15 (-12) := verified 15 (-12) 1068 44 44 890 377 (by decide +kernel) cross259
theorem h260 : Hit 15 (-10) := verified 15 (-10) 478 39 39 712 337 (by decide +kernel) cross260
theorem h261 : Hit 15 (-8) := verified 15 (-8) 503 39 39 634 337 (by decide +kernel) cross261
theorem h262 : Hit 15 (-6) := verified 15 (-6) 859 41 41 586 355 (by decide +kernel) cross262
theorem h263 : Hit 15 (-4) := verified 15 (-4) 562 39 39 478 337 (by decide +kernel) cross263
theorem h264 : Hit 15 (-2) := verified 15 (-2) 537 39 39 400 337 (by decide +kernel) cross264
theorem h265 : Hit 15 (0) := verified 15 (0) 507 36 36 298 313 (by decide +kernel) cross265
theorem h266 : Hit 15 (2) := verified 15 (2) 639 39 39 400 493 (by decide +kernel) cross266
theorem h267 : Hit 15 (4) := verified 15 (4) 657 39 39 361 532 (by decide +kernel) cross267
theorem h268 : Hit 15 (6) := verified 15 (6) 617 39 39 322 571 (by decide +kernel) cross268
theorem h269 : Hit 15 (8) := verified 15 (8) 971 39 39 400 727 (by decide +kernel) cross269
theorem h270 : Hit 15 (10) := verified 15 (10) 639 39 39 361 766 (by decide +kernel) cross270
theorem h271 : Hit 15 (12) := verified 15 (12) 2758 73 73 760 1651 (by decide +kernel) cross271
theorem h272 : Hit 15 (14) := verified 15 (14) 1068 46 46 378 1037 (by decide +kernel) cross272
theorem h273 : Hit 15 (16) := verified 15 (16) 2399 48 48 394 1177 (by decide +kernel) cross273
theorem h274 : Hit 15 (18) := verified 15 (18) 1325 47 47 433 1294 (by decide +kernel) cross274
theorem h275 : Hit 15 (20) := verified 15 (20) 1521 47 47 433 1388 (by decide +kernel) cross275
theorem h276 : Hit 15 (22) := verified 15 (22) 5625 61 61 1606 2963 (by decide +kernel) cross276
theorem h277 : Hit 15 (24) := verified 15 (24) 7810 103 104 2493 5004 (by decide +kernel) cross277
theorem h278 : Hit 15 (26) := verified 15 (26) 2683 50 50 960 2275 (by decide +kernel) cross278
theorem h279 : Hit 15 (30) := verified 15 (30) 7703 112 111 5997 9342 (by decide +kernel) cross279
theorem h280 : Hit 17 (-42) := verified 17 (-42) 7110 147 147 10976 4819 (by decide +kernel) cross280
theorem h281 : Hit 17 (-38) := verified 17 (-38) 14247 85 85 5299 2086 (by decide +kernel) cross281
theorem h282 : Hit 17 (-32) := verified 17 (-32) 2752 56 56 2866 1091 (by decide +kernel) cross282
theorem h283 : Hit 17 (-30) := verified 17 (-30) 9151 83 83 4593 2120 (by decide +kernel) cross283
theorem h284 : Hit 17 (-28) := verified 17 (-28) 6508 108 107 5204 2225 (by decide +kernel) cross284
theorem h285 : Hit 17 (-26) := verified 17 (-26) 9236 134 133 6741 3300 (by decide +kernel) cross285
theorem h286 : Hit 17 (-24) := verified 17 (-24) 3371 52 52 1778 547 (by decide +kernel) cross286
theorem h287 : Hit 17 (-22) := verified 17 (-22) 16804 126 127 5221 2444 (by decide +kernel) cross287
theorem h288 : Hit 17 (-20) := verified 17 (-20) 2381 57 57 1834 711 (by decide +kernel) cross288
theorem h289 : Hit 17 (-18) := verified 17 (-18) 11018 101 100 17615 15832 (by decide +kernel) cross289
theorem h290 : Hit 17 (-16) := verified 17 (-16) 1987 52 52 1362 547 (by decide +kernel) cross290
theorem h291 : Hit 17 (-14) := verified 17 (-14) 3114 71 71 1654 677 (by decide +kernel) cross291
theorem h292 : Hit 17 (-12) := verified 17 (-12) 4358 63 63 1788 1049 (by decide +kernel) cross292
theorem h293 : Hit 17 (-10) := verified 17 (-10) 1592 49 49 1336 863 (by decide +kernel) cross293
theorem h294 : Hit 17 (-8) := verified 17 (-8) 472 41 41 666 355 (by decide +kernel) cross294
theorem h295 : Hit 17 (-6) := verified 17 (-6) 500 41 41 584 355 (by decide +kernel) cross295
theorem h296 : Hit 17 (-4) := verified 17 (-4) 1750 53 53 1177 982 (by decide +kernel) cross296
theorem h297 : Hit 17 (-2) := verified 17 (-2) 497 41 41 420 355 (by decide +kernel) cross297
theorem h298 : Hit 17 (0) := verified 17 (0) 519 41 41 338 355 (by decide +kernel) cross298
theorem h299 : Hit 17 (2) := verified 17 (2) 750 41 41 338 437 (by decide +kernel) cross299
theorem h300 : Hit 17 (4) := verified 17 (4) 1025 43 43 354 543 (by decide +kernel) cross300
theorem h301 : Hit 17 (6) := verified 17 (6) 817 46 46 378 671 (by decide +kernel) cross301
theorem h302 : Hit 17 (8) := verified 17 (8) 801 46 46 378 763 (by decide +kernel) cross302
theorem h303 : Hit 17 (10) := verified 17 (10) 1666 52 52 426 963 (by decide +kernel) cross303
theorem h304 : Hit 17 (12) := verified 17 (12) 907 46 46 378 947 (by decide +kernel) cross304
theorem h305 : Hit 17 (14) := verified 17 (14) 808 46 46 378 1039 (by decide +kernel) cross305
theorem h306 : Hit 17 (16) := verified 17 (16) 813 46 46 378 1131 (by decide +kernel) cross306
theorem h307 : Hit 17 (18) := verified 17 (18) 2327 60 60 551 1648 (by decide +kernel) cross307
theorem h308 : Hit 17 (20) := verified 17 (20) 1564 49 49 500 1497 (by decide +kernel) cross308
theorem h309 : Hit 17 (24) := verified 17 (24) 2581 53 53 648 1937 (by decide +kernel) cross309
theorem h310 : Hit 17 (26) := verified 17 (26) 5308 63 63 1214 2869 (by decide +kernel) cross310
theorem h311 : Hit 17 (28) := verified 17 (28) 7610 94 94 2304 4953 (by decide +kernel) cross311
theorem h312 : Hit 17 (30) := verified 17 (30) 8683 64 64 1554 3491 (by decide +kernel) cross312
theorem h313 : Hit 17 (32) := verified 17 (32) 5610 92 92 2251 5212 (by decide +kernel) cross313
theorem h314 : Hit 19 (-38) := verified 19 (-38) 10954 90 90 6138 2737 (by decide +kernel) cross314
theorem h315 : Hit 19 (-36) := verified 19 (-36) 5323 70 70 3872 1371 (by decide +kernel) cross315
theorem h316 : Hit 19 (-32) := verified 19 (-32) 2874 60 60 3250 1349 (by decide +kernel) cross316
theorem h317 : Hit 19 (-30) := verified 19 (-30) 5261 68 68 3758 1737 (by decide +kernel) cross317
theorem h318 : Hit 19 (-28) := verified 19 (-28) 11234 146 145 7641 3600 (by decide +kernel) cross318
theorem h319 : Hit 19 (-26) := verified 19 (-26) 3127 58 58 2620 1131 (by decide +kernel) cross319
theorem h320 : Hit 19 (-24) := verified 19 (-24) 3178 58 58 2504 1131 (by decide +kernel) cross320
theorem h321 : Hit 19 (-22) := verified 19 (-22) 2087 54 54 1738 569 (by decide +kernel) cross321
theorem h322 : Hit 19 (-20) := verified 19 (-20) 2558 52 52 2351 1330 (by decide +kernel) cross322
theorem h323 : Hit 19 (-16) := verified 19 (-16) 2165 51 51 1285 488 (by decide +kernel) cross323
theorem h324 : Hit 19 (-14) := verified 19 (-14) 1711 64 64 1546 669 (by decide +kernel) cross324
theorem h325 : Hit 19 (-12) := verified 19 (-12) 2112 53 53 1125 508 (by decide +kernel) cross325
theorem h326 : Hit 19 (-8) := verified 19 (-8) 2164 54 54 1201 788 (by decide +kernel) cross326
theorem h327 : Hit 19 (-6) := verified 19 (-6) 529 43 43 612 373 (by decide +kernel) cross327
theorem h328 : Hit 19 (-4) := verified 19 (-4) 13158 177 178 46154 45461 (by decide +kernel) cross328
theorem h329 : Hit 19 (-2) := verified 19 (-2) 8271 83 84 20788 20639 (by decide +kernel) cross329
theorem h330 : Hit 19 (0) := verified 19 (0) 2035 66 66 604 623 (by decide +kernel) cross330
theorem h331 : Hit 19 (2) := verified 19 (2) 540 43 43 354 459 (by decide +kernel) cross331
theorem h332 : Hit 19 (4) := verified 19 (4) 776 48 48 394 605 (by decide +kernel) cross332
theorem h333 : Hit 19 (8) := verified 19 (8) 1133 51 51 418 845 (by decide +kernel) cross333
theorem h334 : Hit 19 (10) := verified 19 (10) 1090 50 50 410 929 (by decide +kernel) cross334
theorem h335 : Hit 19 (12) := verified 19 (12) 2292 57 57 580 1283 (by decide +kernel) cross335
theorem h336 : Hit 19 (14) := verified 19 (14) 6627 61 61 1541 2414 (by decide +kernel) cross336
theorem h337 : Hit 19 (16) := verified 19 (16) 1727 54 54 496 1379 (by decide +kernel) cross337
theorem h338 : Hit 19 (18) := verified 19 (18) 1465 54 54 496 1487 (by decide +kernel) cross338
theorem h339 : Hit 19 (20) := verified 19 (20) 1412 51 51 469 1508 (by decide +kernel) cross339
theorem h340 : Hit 19 (22) := verified 19 (22) 3869 63 63 895 2300 (by decide +kernel) cross340
theorem h341 : Hit 19 (24) := verified 19 (24) 7153 66 66 1277 2880 (by decide +kernel) cross341
theorem h342 : Hit 19 (26) := verified 19 (26) 4737 67 67 1292 3053 (by decide +kernel) cross342
theorem h343 : Hit 19 (28) := verified 19 (28) 7010 86 86 2096 4523 (by decide +kernel) cross343
theorem h344 : Hit 19 (30) := verified 19 (30) 7135 110 111 2663 6012 (by decide +kernel) cross344
theorem h345 : Hit 19 (32) := verified 19 (32) 6299 104 104 3069 6416 (by decide +kernel) cross345
theorem h346 : Hit 19 (34) := verified 19 (34) 5662 96 96 2349 5632 (by decide +kernel) cross346
theorem h347 : Hit 21 (-40) := verified 21 (-40) 14846 78 78 5166 2067 (by decide +kernel) cross347
theorem h348 : Hit 21 (-38) := verified 21 (-38) 10937 90 90 6138 2739 (by decide +kernel) cross348
theorem h349 : Hit 21 (-36) := verified 21 (-36) 4248 68 68 3758 1331 (by decide +kernel) cross349
theorem h350 : Hit 21 (-34) := verified 21 (-34) 14387 131 130 8679 4280 (by decide +kernel) cross350
theorem h351 : Hit 21 (-30) := verified 21 (-30) 2716 59 59 2901 1152 (by decide +kernel) cross351
theorem h352 : Hit 21 (-28) := verified 21 (-28) 4307 61 61 3427 1740 (by decide +kernel) cross352
theorem h353 : Hit 21 (-26) := verified 21 (-26) 11039 146 145 7349 3600 (by decide +kernel) cross353
theorem h354 : Hit 21 (-24) := verified 21 (-24) 2430 58 58 2214 843 (by decide +kernel) cross354
theorem h355 : Hit 21 (-22) := verified 21 (-22) 2455 58 58 2156 901 (by decide +kernel) cross355
theorem h356 : Hit 21 (-20) := verified 21 (-20) 2396 58 58 2040 901 (by decide +kernel) cross356
theorem h357 : Hit 21 (-18) := verified 21 (-18) 2988 59 59 1900 859 (by decide +kernel) cross357
theorem h358 : Hit 21 (-16) := verified 21 (-16) 1149 53 53 1335 508 (by decide +kernel) cross358
theorem h359 : Hit 21 (-14) := verified 21 (-14) 2399 55 55 1277 528 (by decide +kernel) cross359
theorem h360 : Hit 21 (-12) := verified 21 (-12) 1759 53 53 1229 614 (by decide +kernel) cross360
theorem h361 : Hit 21 (-10) := verified 21 (-10) 2079 56 56 1130 591 (by decide +kernel) cross361
theorem h362 : Hit 21 (-8) := verified 21 (-8) 2366 63 63 1459 976 (by decide +kernel) cross362
theorem h363 : Hit 21 (-6) := verified 21 (-6) 9948 109 108 3311 2684 (by decide +kernel) cross363
theorem h364 : Hit 21 (-4) := verified 21 (-4) 1096 50 50 860 681 (by decide +kernel) cross364
theorem h365 : Hit 21 (-2) := verified 21 (-2) 1270 53 53 593 508 (by decide +kernel) cross365
theorem h366 : Hit 21 (0) := verified 21 (0) 668 47 47 386 407 (by decide +kernel) cross366
theorem h367 : Hit 21 (2) := verified 21 (2) 953 50 50 610 731 (by decide +kernel) cross367
theorem h368 : Hit 21 (4) := verified 21 (4) 771 50 50 410 631 (by decide +kernel) cross368
theorem h369 : Hit 21 (6) := verified 21 (6) 2651 58 58 648 1017 (by decide +kernel) cross369
theorem h370 : Hit 21 (8) := verified 21 (8) 794 50 50 410 831 (by decide +kernel) cross370
theorem h371 : Hit 21 (10) := verified 21 (10) 1965 57 57 926 1517 (by decide +kernel) cross371
theorem h372 : Hit 21 (12) := verified 21 (12) 845 50 50 410 1031 (by decide +kernel) cross372
theorem h373 : Hit 21 (14) := verified 21 (14) 2308 53 53 964 1727 (by decide +kernel) cross373
theorem h374 : Hit 21 (18) := verified 21 (18) 1647 53 53 487 1462 (by decide +kernel) cross374
theorem h375 : Hit 21 (20) := verified 21 (20) 1647 53 53 593 1674 (by decide +kernel) cross375
theorem h376 : Hit 21 (22) := verified 21 (22) 2476 53 53 805 1992 (by decide +kernel) cross376
theorem h377 : Hit 21 (26) := verified 21 (26) 9789 80 80 1947 4048 (by decide +kernel) cross377
theorem h378 : Hit 21 (28) := verified 21 (28) 9477 90 90 2188 4729 (by decide +kernel) cross378
theorem h379 : Hit 21 (30) := verified 21 (30) 5711 97 97 2372 5303 (by decide +kernel) cross379
theorem h380 : Hit 21 (32) := verified 21 (32) 5870 106 106 3445 6858 (by decide +kernel) cross380
theorem h381 : Hit 21 (34) := verified 21 (34) 5752 101 101 2573 6028 (by decide +kernel) cross381
theorem h382 : Hit 21 (36) := verified 21 (36) 5738 102 102 2701 6394 (by decide +kernel) cross382
theorem h383 : Hit 23 (-40) := verified 23 (-40) 5761 73 73 4690 1793 (by decide +kernel) cross383
theorem h384 : Hit 23 (-36) := verified 23 (-36) 4567 70 70 3868 1371 (by decide +kernel) cross384
theorem h385 : Hit 23 (-32) := verified 23 (-32) 2764 62 62 3172 1211 (by decide +kernel) cross385
theorem h386 : Hit 23 (-26) := verified 23 (-26) 3090 65 65 3260 1593 (by decide +kernel) cross386
theorem h387 : Hit 23 (-22) := verified 23 (-22) 7156 67 67 3765 2314 (by decide +kernel) cross387
theorem h388 : Hit 23 (-20) := verified 23 (-20) 14798 94 94 4447 2590 (by decide +kernel) cross388
theorem h389 : Hit 23 (-18) := verified 23 (-18) 2113 57 57 1606 603 (by decide +kernel) cross389
theorem h390 : Hit 23 (-16) := verified 23 (-16) 1360 55 55 1385 528 (by decide +kernel) cross390
theorem h391 : Hit 23 (-14) := verified 23 (-14) 5656 74 74 2759 1746 (by decide +kernel) cross391
theorem h392 : Hit 23 (-12) := verified 23 (-12) 1515 56 56 1187 538 (by decide +kernel) cross392
theorem h393 : Hit 23 (-10) := verified 23 (-10) 1702 55 55 1165 638 (by decide +kernel) cross393
theorem h394 : Hit 23 (-8) := verified 23 (-8) 1564 55 55 945 528 (by decide +kernel) cross394
theorem h395 : Hit 23 (-6) := verified 23 (-6) 1767 55 55 945 638 (by decide +kernel) cross395
theorem h396 : Hit 23 (-4) := verified 23 (-4) 5045 67 67 1291 1046 (by decide +kernel) cross396
theorem h397 : Hit 23 (0) := verified 23 (0) 1222 55 55 505 528 (by decide +kernel) cross397
theorem h398 : Hit 23 (2) := verified 23 (2) 856 52 52 426 553 (by decide +kernel) cross398
theorem h399 : Hit 23 (4) := verified 23 (4) 811 52 52 426 657 (by decide +kernel) cross399
theorem h400 : Hit 23 (6) := verified 23 (6) 876 52 52 426 761 (by decide +kernel) cross400
theorem h401 : Hit 23 (8) := verified 23 (8) 1575 58 58 532 1019 (by decide +kernel) cross401
theorem h402 : Hit 23 (10) := verified 23 (10) 2361 55 55 505 1078 (by decide +kernel) cross402
theorem h403 : Hit 23 (12) := verified 23 (12) 1316 55 55 505 1188 (by decide +kernel) cross403
theorem h404 : Hit 23 (14) := verified 23 (14) 8801 85 85 1815 3028 (by decide +kernel) cross404
theorem h405 : Hit 23 (16) := verified 23 (16) 1803 55 55 505 1408 (by decide +kernel) cross405
theorem h406 : Hit 23 (18) := verified 23 (18) 2141 60 60 615 1718 (by decide +kernel) cross406
theorem h407 : Hit 23 (20) := verified 23 (20) 1994 59 59 840 2043 (by decide +kernel) cross407
theorem h408 : Hit 23 (24) := verified 23 (24) 3189 57 57 580 1971 (by decide +kernel) cross408
theorem h409 : Hit 23 (26) := verified 23 (26) 4238 70 70 1348 3191 (by decide +kernel) cross409
theorem h410 : Hit 23 (32) := verified 23 (32) 5501 94 94 2295 5326 (by decide +kernel) cross410
theorem h411 : Hit 23 (34) := verified 23 (34) 5968 112 112 4089 7920 (by decide +kernel) cross411
theorem h412 : Hit 23 (36) := verified 23 (36) 5652 100 100 2445 6068 (by decide +kernel) cross412
theorem h413 : Hit 23 (38) := verified 23 (38) 5796 106 106 3019 7070 (by decide +kernel) cross413
theorem h414 : Hit 25 (-42) := verified 25 (-42) 6584 138 138 9182 3411 (by decide +kernel) cross414
theorem h415 : Hit 25 (-38) := verified 25 (-38) 18599 157 156 10390 4487 (by decide +kernel) cross415
theorem h416 : Hit 25 (-36) := verified 25 (-36) 6386 87 87 4818 1711 (by decide +kernel) cross416
theorem h417 : Hit 25 (-34) := verified 25 (-34) 26843 126 126 7965 3706 (by decide +kernel) cross417
theorem h418 : Hit 25 (-32) := verified 25 (-32) 4489 78 78 4002 1531 (by decide +kernel) cross418
theorem h419 : Hit 25 (-26) := verified 25 (-26) 3267 64 64 2890 1251 (by decide +kernel) cross419
theorem h420 : Hit 25 (-24) := verified 25 (-24) 2581 62 62 2490 1027 (by decide +kernel) cross420
theorem h421 : Hit 25 (-22) := verified 25 (-22) 3367 64 64 2634 1251 (by decide +kernel) cross421
theorem h422 : Hit 25 (-20) := verified 25 (-20) 5379 69 69 2706 1351 (by decide +kernel) cross422
theorem h423 : Hit 25 (-18) := verified 25 (-18) 3032 62 62 2428 1337 (by decide +kernel) cross423
theorem h424 : Hit 25 (-16) := verified 25 (-16) 2149 59 59 2075 1156 (by decide +kernel) cross424
theorem h425 : Hit 25 (-10) := verified 25 (-10) 1468 57 57 1093 548 (by decide +kernel) cross425
theorem h426 : Hit 25 (-8) := verified 25 (-8) 12863 109 108 4954 4115 (by decide +kernel) cross426
theorem h427 : Hit 25 (-6) := verified 25 (-6) 1631 57 57 865 548 (by decide +kernel) cross427
theorem h428 : Hit 25 (-4) := verified 25 (-4) 2583 65 65 1115 880 (by decide +kernel) cross428
theorem h429 : Hit 25 (0) := verified 25 (0) 4721 68 68 1449 1474 (by decide +kernel) cross429
theorem h430 : Hit 25 (4) := verified 25 (4) 1220 57 57 523 776 (by decide +kernel) cross430
theorem h431 : Hit 25 (6) := verified 25 (6) 7038 101 102 15076 15713 (by decide +kernel) cross431
theorem h432 : Hit 25 (8) := verified 25 (8) 2228 60 60 2470 2975 (by decide +kernel) cross432
theorem h433 : Hit 25 (10) := verified 25 (10) 1640 57 57 637 1232 (by decide +kernel) cross433
theorem h434 : Hit 25 (12) := verified 25 (12) 4562 84 84 1377 2410 (by decide +kernel) cross434
theorem h435 : Hit 25 (14) := verified 25 (14) 2312 57 57 1093 1916 (by decide +kernel) cross435
theorem h436 : Hit 25 (16) := verified 25 (16) 1705 57 57 637 1574 (by decide +kernel) cross436
theorem h437 : Hit 25 (18) := verified 25 (18) 1650 57 57 637 1688 (by decide +kernel) cross437
theorem h438 : Hit 25 (22) := verified 25 (22) 2756 59 59 600 1923 (by decide +kernel) cross438
theorem h439 : Hit 25 (24) := verified 25 (24) 6074 72 72 1746 3499 (by decide +kernel) cross439
theorem h440 : Hit 25 (26) := verified 25 (26) 4226 72 72 1386 3283 (by decide +kernel) cross440
theorem h441 : Hit 25 (28) := verified 25 (28) 6136 76 76 1842 3995 (by decide +kernel) cross441
theorem h442 : Hit 25 (30) := verified 25 (30) 6272 125 125 5693 9468 (by decide +kernel) cross442
theorem h443 : Hit 25 (32) := verified 25 (32) 6064 117 117 4389 8158 (by decide +kernel) cross443
theorem h444 : Hit 25 (34) := verified 25 (34) 5552 98 98 2393 5750 (by decide +kernel) cross444
theorem h445 : Hit 25 (36) := verified 25 (36) 6026 116 116 4467 8668 (by decide +kernel) cross445
theorem h446 : Hit 25 (38) := verified 25 (38) 5730 104 104 2751 6728 (by decide +kernel) cross446
theorem h447 : Hit 25 (40) := verified 25 (40) 6611 122 122 5067 9972 (by decide +kernel) cross447
theorem h448 : Hit 27 (-38) := verified 27 (-38) 12669 174 173 12904 6357 (by decide +kernel) cross448
theorem h449 : Hit 27 (-36) := verified 27 (-36) 4656 74 74 4088 1451 (by decide +kernel) cross449
theorem h450 : Hit 27 (-34) := verified 27 (-34) 12920 147 146 27087 22150 (by decide +kernel) cross450
theorem h451 : Hit 27 (-32) := verified 27 (-32) 20877 170 169 10241 4860 (by decide +kernel) cross451
theorem h452 : Hit 27 (-30) := verified 27 (-30) 2768 66 66 3244 1291 (by decide +kernel) cross452
theorem h453 : Hit 27 (-28) := verified 27 (-28) 5278 70 70 3304 1371 (by decide +kernel) cross453
theorem h454 : Hit 27 (-26) := verified 27 (-26) 2751 66 66 2980 1291 (by decide +kernel) cross454
theorem h455 : Hit 27 (-24) := verified 27 (-24) 2693 65 65 2805 1272 (by decide +kernel) cross455
theorem h456 : Hit 27 (-22) := verified 27 (-22) 6827 82 82 3388 1611 (by decide +kernel) cross456
theorem h457 : Hit 27 (-20) := verified 27 (-20) 4537 68 68 2662 1329 (by decide +kernel) cross457
theorem h458 : Hit 27 (-18) := verified 27 (-18) 2663 68 68 2458 1261 (by decide +kernel) cross458
theorem h459 : Hit 27 (-16) := verified 27 (-16) 2666 67 67 2288 1243 (by decide +kernel) cross459
theorem h460 : Hit 27 (-14) := verified 27 (-14) 6822 83 83 3506 2371 (by decide +kernel) cross460
theorem h461 : Hit 27 (-12) := verified 27 (-12) 3754 71 71 2712 1887 (by decide +kernel) cross461
theorem h462 : Hit 27 (-10) := verified 27 (-10) 3986 66 66 1335 702 (by decide +kernel) cross462
theorem h463 : Hit 27 (-8) := verified 27 (-8) 3576 72 72 2246 1697 (by decide +kernel) cross463
theorem h464 : Hit 27 (-6) := verified 27 (-6) 2843 68 68 1581 1200 (by decide +kernel) cross464
theorem h465 : Hit 27 (-4) := verified 27 (-4) 11518 287 287 29571 28450 (by decide +kernel) cross465
theorem h466 : Hit 27 (-2) := verified 27 (-2) 2003 59 59 1013 922 (by decide +kernel) cross466
theorem h467 : Hit 27 (0) := verified 27 (0) 3268 68 68 1445 1472 (by decide +kernel) cross467
theorem h468 : Hit 27 (2) := verified 27 (2) 2978 62 62 943 1094 (by decide +kernel) cross468
theorem h469 : Hit 27 (4) := verified 27 (4) 1478 59 59 541 804 (by decide +kernel) cross469
theorem h470 : Hit 27 (6) := verified 27 (6) 1819 59 59 600 981 (by decide +kernel) cross470
theorem h471 : Hit 27 (8) := verified 27 (8) 4023 80 80 4332 4999 (by decide +kernel) cross471
theorem h472 : Hit 27 (10) := verified 27 (10) 4233 62 62 817 1464 (by decide +kernel) cross472
theorem h473 : Hit 27 (12) := verified 27 (12) 2161 61 61 620 1379 (by decide +kernel) cross473
theorem h474 : Hit 27 (14) := verified 27 (14) 18962 370 369 58850 64043 (by decide +kernel) cross474
theorem h475 : Hit 27 (16) := verified 27 (16) 10217 131 130 1492 3599 (by decide +kernel) cross475
theorem h476 : Hit 27 (18) := verified 27 (18) 2192 61 61 620 1745 (by decide +kernel) cross476
theorem h477 : Hit 27 (20) := verified 27 (20) 16786 196 196 4407 8354 (by decide +kernel) cross477
theorem h478 : Hit 27 (22) := verified 27 (22) 5127 80 80 1544 3331 (by decide +kernel) cross478
theorem h479 : Hit 27 (24) := verified 27 (24) 11789 112 113 2151 4890 (by decide +kernel) cross479
theorem h480 : Hit 27 (26) := verified 27 (26) 7215 80 80 1940 4047 (by decide +kernel) cross480
theorem h481 : Hit 27 (34) := verified 27 (34) 5968 116 116 4233 8204 (by decide +kernel) cross481
theorem h482 : Hit 27 (36) := verified 27 (36) 5610 102 102 2491 6190 (by decide +kernel) cross482
theorem h483 : Hit 27 (38) := verified 27 (38) 6078 120 120 4861 9448 (by decide +kernel) cross483
theorem h484 : Hit 27 (40) := verified 27 (40) 5766 108 108 3073 7420 (by decide +kernel) cross484
theorem h485 : Hit 27 (42) := verified 27 (42) 6064 119 119 4463 9488 (by decide +kernel) cross485
theorem h486 : Hit 29 (-42) := verified 29 (-42) 9603 158 157 23420 16855 (by decide +kernel) cross486
theorem h487 : Hit 29 (-40) := verified 29 (-40) 8024 86 86 5522 2111 (by decide +kernel) cross487
theorem h488 : Hit 29 (-38) := verified 29 (-38) 6169 129 129 8059 3186 (by decide +kernel) cross488
theorem h489 : Hit 29 (-36) := verified 29 (-36) 4545 76 76 4198 1491 (by decide +kernel) cross489
theorem h490 : Hit 29 (-34) := verified 29 (-34) 10691 79 79 4208 1551 (by decide +kernel) cross490
theorem h491 : Hit 29 (-30) := verified 29 (-30) 4345 77 77 4022 1741 (by decide +kernel) cross491
theorem h492 : Hit 29 (-28) := verified 29 (-28) 3786 68 68 3206 1331 (by decide +kernel) cross492
theorem h493 : Hit 29 (-22) := verified 29 (-22) 5636 71 71 3631 2098 (by decide +kernel) cross493
theorem h494 : Hit 29 (-18) := verified 29 (-18) 3184 68 68 2526 1331 (by decide +kernel) cross494
theorem h495 : Hit 29 (-16) := verified 29 (-16) 2666 69 69 2356 1281 (by decide +kernel) cross495
theorem h496 : Hit 29 (-10) := verified 29 (-10) 3419 68 68 2258 1607 (by decide +kernel) cross496
theorem h497 : Hit 29 (-8) := verified 29 (-8) 10886 80 80 4254 3643 (by decide +kernel) cross497
theorem h498 : Hit 29 (-6) := verified 29 (-6) 3071 68 68 1914 1535 (by decide +kernel) cross498
theorem h499 : Hit 29 (-4) := verified 29 (-4) 4764 69 69 2084 1837 (by decide +kernel) cross499
theorem h500 : Hit 29 (-2) := verified 29 (-2) 3445 72 72 1526 1411 (by decide +kernel) cross500
theorem h501 : Hit 29 (0) := verified 29 (0) 7152 116 116 5268 5297 (by decide +kernel) cross501
theorem h502 : Hit 29 (2) := verified 29 (2) 6507 70 70 1900 2069 (by decide +kernel) cross502
theorem h503 : Hit 29 (4) := verified 29 (4) 3032 68 68 1302 1603 (by decide +kernel) cross503
theorem h504 : Hit 29 (6) := verified 29 (6) 5359 70 70 1482 1931 (by decide +kernel) cross504
theorem h505 : Hit 29 (8) := verified 29 (8) 3019 65 65 922 1471 (by decide +kernel) cross505
theorem h506 : Hit 29 (12) := verified 29 (12) 3074 72 72 1382 2275 (by decide +kernel) cross506
theorem h507 : Hit 29 (14) := verified 29 (14) 6038 74 74 1644 2709 (by decide +kernel) cross507
theorem h508 : Hit 29 (16) := verified 29 (16) 3109 72 72 1382 2563 (by decide +kernel) cross508
theorem h509 : Hit 29 (20) := verified 29 (20) 5343 76 76 1842 3391 (by decide +kernel) cross509
theorem h510 : Hit 29 (22) := verified 29 (22) 4723 76 76 1462 3163 (by decide +kernel) cross510
theorem h511 : Hit 29 (24) := verified 29 (24) 6631 80 80 1938 3887 (by decide +kernel) cross511
theorem h512 : Hit 29 (26) := verified 29 (26) 5896 98 98 2389 4966 (by decide +kernel) cross512
theorem h513 : Hit 29 (28) := verified 29 (28) 5548 102 102 2489 5374 (by decide +kernel) cross513
theorem h514 : Hit 29 (30) := verified 29 (30) 6651 88 87 4437 7076 (by decide +kernel) cross514
theorem h515 : Hit 29 (32) := verified 29 (32) 5912 116 116 3999 7740 (by decide +kernel) cross515
theorem h516 : Hit 29 (36) := verified 29 (36) 6026 120 120 4619 8968 (by decide +kernel) cross516
theorem h517 : Hit 29 (38) := verified 29 (38) 5662 106 106 2589 6646 (by decide +kernel) cross517
theorem h518 : Hit 29 (40) := verified 29 (40) 6154 98 97 4163 8072 (by decide +kernel) cross518
theorem h519 : Hit 29 (42) := verified 29 (42) 6066 114 114 4043 8860 (by decide +kernel) cross519
theorem h520 : Hit 29 (44) := verified 29 (44) 5964 118 118 4305 9526 (by decide +kernel) cross520
theorem h521 : Hit 31 (-36) := verified 31 (-36) 5318 81 81 4878 1993 (by decide +kernel) cross521
theorem h522 : Hit 31 (-34) := verified 31 (-34) 4866 81 81 4716 1993 (by decide +kernel) cross522
theorem h523 : Hit 31 (-24) := verified 31 (-24) 3897 81 81 3504 1591 (by decide +kernel) cross523
theorem h524 : Hit 31 (-20) := verified 31 (-20) 2998 70 70 2740 1371 (by decide +kernel) cross524
theorem h525 : Hit 31 (-16) := verified 31 (-16) 15851 297 296 23967 19262 (by decide +kernel) cross525
theorem h526 : Hit 31 (-14) := verified 31 (-14) 3049 70 70 2320 1371 (by decide +kernel) cross526
theorem h527 : Hit 31 (-12) := verified 31 (-12) 2899 70 70 2180 1371 (by decide +kernel) cross527
theorem h528 : Hit 31 (-10) := verified 31 (-10) 3565 70 70 2040 1371 (by decide +kernel) cross528
theorem h529 : Hit 31 (-8) := verified 31 (-8) 2863 70 70 1900 1371 (by decide +kernel) cross529
theorem h530 : Hit 31 (-6) := verified 31 (-6) 3001 70 70 1760 1371 (by decide +kernel) cross530
theorem h531 : Hit 31 (-4) := verified 31 (-4) 2863 70 70 1620 1371 (by decide +kernel) cross531
theorem h532 : Hit 31 (-2) := verified 31 (-2) 5097 70 70 1620 1511 (by decide +kernel) cross532
theorem h533 : Hit 31 (0) := verified 31 (0) 2872 70 70 1340 1371 (by decide +kernel) cross533
theorem h534 : Hit 31 (2) := verified 31 (2) 3264 70 70 1340 1511 (by decide +kernel) cross534
theorem h535 : Hit 31 (4) := verified 31 (4) 3252 70 70 1340 1651 (by decide +kernel) cross535
theorem h536 : Hit 31 (6) := verified 31 (6) 5781 83 83 1766 2295 (by decide +kernel) cross536
theorem h537 : Hit 31 (8) := verified 31 (8) 3096 74 74 1420 2043 (by decide +kernel) cross537
theorem h538 : Hit 31 (10) := verified 31 (10) 7033 81 81 1803 2644 (by decide +kernel) cross538
theorem h539 : Hit 31 (12) := verified 31 (12) 4406 76 76 1688 2631 (by decide +kernel) cross539
theorem h540 : Hit 31 (14) := verified 31 (14) 3611 77 77 1480 2589 (by decide +kernel) cross540
theorem h541 : Hit 31 (16) := verified 31 (16) 6414 123 123 4733 6732 (by decide +kernel) cross541
theorem h542 : Hit 31 (18) := verified 31 (18) 4184 78 78 1500 2935 (by decide +kernel) cross542
theorem h543 : Hit 31 (20) := verified 31 (20) 4097 78 78 1500 3091 (by decide +kernel) cross543
theorem h544 : Hit 31 (22) := verified 31 (22) 13648 114 115 2759 5320 (by decide +kernel) cross544
theorem h545 : Hit 31 (24) := verified 31 (24) 5633 101 101 2462 4917 (by decide +kernel) cross545
theorem h546 : Hit 31 (26) := verified 31 (26) 5418 98 98 2387 4966 (by decide +kernel) cross546
theorem h547 : Hit 31 (28) := verified 31 (28) 5553 104 104 2537 5480 (by decide +kernel) cross547
theorem h548 : Hit 31 (30) := verified 31 (30) 5626 106 106 2587 5798 (by decide +kernel) cross548
theorem h549 : Hit 31 (32) := verified 31 (32) 6278 129 129 5484 9643 (by decide +kernel) cross549
theorem h550 : Hit 31 (34) := verified 31 (34) 5990 120 120 4377 8488 (by decide +kernel) cross550
theorem h551 : Hit 31 (36) := verified 31 (36) 6650 92 91 5745 9052 (by decide +kernel) cross551
theorem h552 : Hit 31 (38) := verified 31 (38) 6078 124 124 5021 9764 (by decide +kernel) cross552
theorem h553 : Hit 31 (40) := verified 31 (40) 5738 112 112 2961 7472 (by decide +kernel) cross553
theorem h554 : Hit 31 (42) := verified 31 (42) 6212 98 97 4359 8464 (by decide +kernel) cross554
theorem h555 : Hit 31 (44) := verified 31 (44) 5897 118 118 3831 9054 (by decide +kernel) cross555
theorem h556 : Hit 33 (-38) := verified 33 (-38) 5536 83 83 5164 2043 (by decide +kernel) cross556
theorem h557 : Hit 33 (-34) := verified 33 (-34) 8756 116 116 11883 7972 (by decide +kernel) cross557
theorem h558 : Hit 33 (-32) := verified 33 (-32) 10202 95 95 5338 2331 (by decide +kernel) cross558
theorem h559 : Hit 33 (-30) := verified 33 (-30) 10029 138 138 6779 2672 (by decide +kernel) cross559
theorem h560 : Hit 33 (-28) := verified 33 (-28) 9135 98 98 4642 1931 (by decide +kernel) cross560
theorem h561 : Hit 33 (-26) := verified 33 (-26) 3700 79 79 3572 1551 (by decide +kernel) cross561
theorem h562 : Hit 33 (-24) := verified 33 (-24) 7086 79 79 3414 1551 (by decide +kernel) cross562
theorem h563 : Hit 33 (-22) := verified 33 (-22) 5180 80 80 3298 1571 (by decide +kernel) cross563
theorem h564 : Hit 33 (-18) := verified 33 (-18) 14938 151 150 6390 3723 (by decide +kernel) cross564
theorem h565 : Hit 33 (-12) := verified 33 (-12) 11972 137 136 39094 37495 (by decide +kernel) cross565
theorem h566 : Hit 33 (-8) := verified 33 (-8) 18034 133 132 41678 40655 (by decide +kernel) cross566
theorem h567 : Hit 33 (-6) := verified 33 (-6) 3221 75 75 1888 1471 (by decide +kernel) cross567
theorem h568 : Hit 33 (-4) := verified 33 (-4) 18264 129 128 68419 67940 (by decide +kernel) cross568
theorem h569 : Hit 33 (-2) := verified 33 (-2) 3657 79 79 1676 1551 (by decide +kernel) cross569
theorem h570 : Hit 33 (0) := verified 33 (0) 3192 76 76 1458 1491 (by decide +kernel) cross570
theorem h571 : Hit 33 (4) := verified 33 (4) 3759 78 78 1498 1843 (by decide +kernel) cross571
theorem h572 : Hit 33 (6) := verified 33 (6) 3682 78 78 1498 1999 (by decide +kernel) cross572
theorem h573 : Hit 33 (8) := verified 33 (8) 11068 92 92 2420 3189 (by decide +kernel) cross573
theorem h574 : Hit 33 (10) := verified 33 (10) 4131 80 80 1538 2371 (by decide +kernel) cross574
theorem h575 : Hit 33 (16) := verified 33 (16) 10214 117 117 8128 10033 (by decide +kernel) cross575
theorem h576 : Hit 33 (18) := verified 33 (18) 4087 80 80 1538 3011 (by decide +kernel) cross576
theorem h577 : Hit 33 (20) := verified 33 (20) 11618 114 115 2189 4522 (by decide +kernel) cross577
theorem h578 : Hit 33 (24) := verified 33 (24) 5350 98 98 2385 4770 (by decide +kernel) cross578
theorem h579 : Hit 33 (26) := verified 33 (26) 5755 111 111 2710 5629 (by decide +kernel) cross579
theorem h580 : Hit 33 (28) := verified 33 (28) 5454 102 102 2485 5374 (by decide +kernel) cross580
theorem h581 : Hit 33 (30) := verified 33 (30) 5604 108 108 2635 5908 (by decide +kernel) cross581
theorem h582 : Hit 33 (32) := verified 33 (32) 5662 110 110 2685 6238 (by decide +kernel) cross582
theorem h583 : Hit 33 (34) := verified 33 (34) 6332 90 89 3999 7058 (by decide +kernel) cross583
theorem h584 : Hit 33 (36) := verified 33 (36) 6026 124 124 4771 9268 (by decide +kernel) cross584
theorem h585 : Hit 33 (38) := verified 33 (38) 6726 92 91 5929 9420 (by decide +kernel) cross585
theorem h586 : Hit 33 (40) := verified 33 (40) 6154 94 93 3991 7744 (by decide +kernel) cross586
theorem h587 : Hit 33 (42) := verified 33 (42) 5796 116 116 3299 8204 (by decide +kernel) cross587
theorem h588 : Hit 33 (44) := verified 33 (44) 7027 98 97 5633 9934 (by decide +kernel) cross588
theorem h589 : Hit 35 (-42) := verified 35 (-42) 5322 100 100 6633 2468 (by decide +kernel) cross589
theorem h590 : Hit 35 (-40) := verified 35 (-40) 9797 162 161 29520 23115 (by decide +kernel) cross590
theorem h591 : Hit 35 (-34) := verified 35 (-34) 5415 92 92 5354 2261 (by decide +kernel) cross591
theorem h592 : Hit 35 (-32) := verified 35 (-32) 4877 85 85 4778 2093 (by decide +kernel) cross592
theorem h593 : Hit 35 (-30) := verified 35 (-30) 3605 80 80 3936 1571 (by decide +kernel) cross593
theorem h594 : Hit 35 (-26) := verified 35 (-26) 24566 235 236 10604 4503 (by decide +kernel) cross594
theorem h595 : Hit 35 (-24) := verified 35 (-24) 13775 76 77 3295 1482 (by decide +kernel) cross595
theorem h596 : Hit 35 (-22) := verified 35 (-22) 3109 78 78 3212 1531 (by decide +kernel) cross596
theorem h597 : Hit 35 (-20) := verified 35 (-20) 3364 82 82 3216 1611 (by decide +kernel) cross597
theorem h598 : Hit 35 (-18) := verified 35 (-18) 3919 81 81 3014 1591 (by decide +kernel) cross598
theorem h599 : Hit 35 (-16) := verified 35 (-16) 3773 81 81 2852 1591 (by decide +kernel) cross599
theorem h600 : Hit 35 (-14) := verified 35 (-14) 3931 81 81 2690 1591 (by decide +kernel) cross600
theorem h601 : Hit 35 (-12) := verified 35 (-12) 3618 80 80 2496 1571 (by decide +kernel) cross601
theorem h602 : Hit 35 (-10) := verified 35 (-10) 3873 81 81 2366 1591 (by decide +kernel) cross602
theorem h603 : Hit 35 (-8) := verified 35 (-8) 3852 81 81 2204 1591 (by decide +kernel) cross603
theorem h604 : Hit 35 (-6) := verified 35 (-6) 7352 91 91 2302 1791 (by decide +kernel) cross604
theorem h605 : Hit 35 (-4) := verified 35 (-4) 8607 114 113 2654 2237 (by decide +kernel) cross605
theorem h606 : Hit 35 (-2) := verified 35 (-2) 4001 81 81 1718 1591 (by decide +kernel) cross606
theorem h607 : Hit 35 (0) := verified 35 (0) 5886 126 126 4847 4882 (by decide +kernel) cross607
theorem h608 : Hit 35 (4) := verified 35 (4) 4001 81 81 1556 1915 (by decide +kernel) cross608
theorem h609 : Hit 35 (6) := verified 35 (6) 7865 99 100 2099 2734 (by decide +kernel) cross609
theorem h610 : Hit 35 (10) := verified 35 (10) 11366 92 92 6642 7597 (by decide +kernel) cross610
theorem h611 : Hit 35 (12) := verified 35 (12) 6427 82 82 1822 2841 (by decide +kernel) cross611
theorem h612 : Hit 35 (14) := verified 35 (14) 4830 99 99 1916 3337 (by decide +kernel) cross612
theorem h613 : Hit 35 (16) := verified 35 (16) 4916 82 82 1658 3005 (by decide +kernel) cross613
theorem h614 : Hit 35 (20) := verified 35 (20) 4046 82 82 1576 3251 (by decide +kernel) cross614
theorem h615 : Hit 35 (24) := verified 35 (24) 5481 106 106 2583 5162 (by decide +kernel) cross615
theorem h616 : Hit 35 (26) := verified 35 (26) 5633 105 105 2558 5323 (by decide +kernel) cross616
theorem h617 : Hit 35 (28) := verified 35 (28) 5815 115 115 2808 6063 (by decide +kernel) cross617
theorem h618 : Hit 35 (30) := verified 35 (30) 5750 108 108 2633 5908 (by decide +kernel) cross618
theorem h619 : Hit 35 (32) := verified 35 (32) 5662 112 112 2733 6352 (by decide +kernel) cross619
theorem h620 : Hit 35 (36) := verified 35 (36) 6126 88 87 3733 6900 (by decide +kernel) cross620
theorem h621 : Hit 35 (40) := verified 35 (40) 6784 92 91 6113 9788 (by decide +kernel) cross621
theorem h622 : Hit 35 (42) := verified 35 (42) 6212 94 93 4179 8120 (by decide +kernel) cross622
theorem h623 : Hit 35 (44) := verified 35 (44) 6611 97 96 4023 8282 (by decide +kernel) cross623
theorem h624 : Hit 37 (-38) := verified 37 (-38) 7326 162 161 14292 8211 (by decide +kernel) cross624
theorem h625 : Hit 37 (-34) := verified 37 (-34) 5263 87 87 5064 2143 (by decide +kernel) cross625
theorem h626 : Hit 37 (-32) := verified 37 (-32) 5010 87 87 4890 2143 (by decide +kernel) cross626
theorem h627 : Hit 37 (-30) := verified 37 (-30) 4894 87 87 4716 2143 (by decide +kernel) cross627
theorem h628 : Hit 37 (-26) := verified 37 (-26) 5014 84 84 3798 1651 (by decide +kernel) cross628
theorem h629 : Hit 37 (-24) := verified 37 (-24) 3240 80 80 3454 1571 (by decide +kernel) cross629
theorem h630 : Hit 37 (-22) := verified 37 (-22) 8535 83 83 3420 1631 (by decide +kernel) cross630
theorem h631 : Hit 37 (-20) := verified 37 (-20) 3462 82 82 3214 1611 (by decide +kernel) cross631
theorem h632 : Hit 37 (-18) := verified 37 (-18) 3284 80 80 2974 1571 (by decide +kernel) cross632
theorem h633 : Hit 37 (-16) := verified 37 (-16) 7665 83 83 2922 1631 (by decide +kernel) cross633
theorem h634 : Hit 37 (-14) := verified 37 (-14) 15593 148 147 5086 3065 (by decide +kernel) cross634
theorem h635 : Hit 37 (-12) := verified 37 (-12) 4176 84 84 2622 1651 (by decide +kernel) cross635
theorem h636 : Hit 37 (-10) := verified 37 (-10) 4242 85 85 2736 1923 (by decide +kernel) cross636
theorem h637 : Hit 37 (-8) := verified 37 (-8) 9351 114 114 3095 2220 (by decide +kernel) cross637
theorem h638 : Hit 37 (-2) := verified 37 (-2) 3284 80 80 1774 1651 (by decide +kernel) cross638
theorem h639 : Hit 37 (0) := verified 37 (0) 20100 137 137 18103 18140 (by decide +kernel) cross639
theorem h640 : Hit 37 (2) := verified 37 (2) 6753 87 87 1932 2143 (by decide +kernel) cross640
theorem h641 : Hit 37 (6) := verified 37 (6) 4378 84 84 1866 2407 (by decide +kernel) cross641
theorem h642 : Hit 37 (8) := verified 37 (8) 13645 111 112 3691 4624 (by decide +kernel) cross642
theorem h643 : Hit 37 (10) := verified 37 (10) 17182 111 111 3242 4389 (by decide +kernel) cross643
theorem h644 : Hit 37 (14) := verified 37 (14) 5782 87 87 2106 3361 (by decide +kernel) cross644
theorem h645 : Hit 37 (16) := verified 37 (16) 4784 99 99 1914 3535 (by decide +kernel) cross645
theorem h646 : Hit 37 (20) := verified 37 (20) 5454 106 106 2581 4738 (by decide +kernel) cross646
theorem h647 : Hit 37 (22) := verified 37 (22) 5478 108 108 2631 5044 (by decide +kernel) cross647
theorem h648 : Hit 37 (24) := verified 37 (24) 10806 122 122 3713 6678 (by decide +kernel) cross648
theorem h649 : Hit 37 (26) := verified 37 (26) 5810 117 117 2856 5935 (by decide +kernel) cross649
theorem h650 : Hit 37 (28) := verified 37 (28) 5755 115 115 2806 6063 (by decide +kernel) cross650
theorem h651 : Hit 37 (30) := verified 37 (30) 5605 112 112 2731 6128 (by decide +kernel) cross651
theorem h652 : Hit 37 (32) := verified 37 (32) 5585 112 112 2731 6352 (by decide +kernel) cross652
theorem h653 : Hit 37 (34) := verified 37 (34) 5714 116 116 3063 7044 (by decide +kernel) cross653
theorem h654 : Hit 37 (36) := verified 37 (36) 5793 120 120 3411 7768 (by decide +kernel) cross654
theorem h655 : Hit 37 (38) := verified 37 (38) 6589 88 87 4261 7604 (by decide +kernel) cross655
theorem h656 : Hit 37 (40) := verified 37 (40) 6157 90 89 3819 7416 (by decide +kernel) cross656
theorem h657 : Hit 37 (42) := verified 37 (42) 7599 97 96 7709 11778 (by decide +kernel) cross657
theorem h658 : Hit 37 (44) := verified 37 (44) 7027 97 96 5575 9836 (by decide +kernel) cross658
theorem h659 : Hit 39 (-36) := verified 39 (-36) 9436 162 161 27252 21495 (by decide +kernel) cross659
theorem h660 : Hit 39 (-34) := verified 39 (-34) 5068 89 89 5180 2193 (by decide +kernel) cross660
theorem h661 : Hit 39 (-32) := verified 39 (-32) 16253 100 100 6329 3168 (by decide +kernel) cross661
theorem h662 : Hit 39 (-28) := verified 39 (-28) 4857 89 89 4646 2193 (by decide +kernel) cross662
theorem h663 : Hit 39 (-26) := verified 39 (-26) 10566 126 126 5687 2450 (by decide +kernel) cross663
theorem h664 : Hit 39 (-24) := verified 39 (-24) 5865 92 92 3980 1811 (by decide +kernel) cross664
theorem h665 : Hit 39 (-22) := verified 39 (-22) 12990 91 91 3754 1791 (by decide +kernel) cross665
theorem h666 : Hit 39 (-20) := verified 39 (-20) 8662 85 85 3332 1671 (by decide +kernel) cross666
theorem h667 : Hit 39 (-18) := verified 39 (-18) 29926 129 130 30741 28440 (by decide +kernel) cross667
theorem h668 : Hit 39 (-16) := verified 39 (-16) 4905 91 91 3208 1791 (by decide +kernel) cross668
theorem h669 : Hit 39 (-14) := verified 39 (-14) 4527 87 87 2890 1711 (by decide +kernel) cross669
theorem h670 : Hit 39 (-12) := verified 39 (-12) 4440 86 86 2684 1691 (by decide +kernel) cross670
theorem h671 : Hit 39 (-10) := verified 39 (-10) 18524 140 139 73396 72045 (by decide +kernel) cross671
theorem h672 : Hit 39 (-8) := verified 39 (-8) 5494 86 86 2598 1949 (by decide +kernel) cross672
theorem h673 : Hit 39 (-6) := verified 39 (-6) 9020 131 131 3424 2677 (by decide +kernel) cross673
theorem h674 : Hit 39 (-4) := verified 39 (-4) 4338 86 86 1996 1691 (by decide +kernel) cross674
theorem h675 : Hit 39 (-2) := verified 39 (-2) 8764 86 86 2168 2035 (by decide +kernel) cross675
theorem h676 : Hit 39 (2) := verified 39 (2) 4557 86 86 2082 2293 (by decide +kernel) cross676
theorem h677 : Hit 39 (6) := verified 39 (6) 5261 89 89 1976 2549 (by decide +kernel) cross677
theorem h678 : Hit 39 (8) := verified 39 (8) 5400 99 99 2404 3235 (by decide +kernel) cross678
theorem h679 : Hit 39 (10) := verified 39 (10) 6111 97 97 2346 3355 (by decide +kernel) cross679
theorem h680 : Hit 39 (12) := verified 39 (12) 6711 90 90 2178 3297 (by decide +kernel) cross680
theorem h681 : Hit 39 (14) := verified 39 (14) 6419 90 90 2178 3477 (by decide +kernel) cross681
theorem h682 : Hit 39 (20) := verified 39 (20) 5963 125 125 3804 6343 (by decide +kernel) cross682
theorem h683 : Hit 39 (22) := verified 39 (22) 5530 112 112 2729 5232 (by decide +kernel) cross683
theorem h684 : Hit 39 (24) := verified 39 (24) 5536 112 112 2729 5456 (by decide +kernel) cross684
theorem h685 : Hit 39 (26) := verified 39 (26) 5637 116 116 2829 5884 (by decide +kernel) cross685
theorem h686 : Hit 39 (28) := verified 39 (28) 5864 121 121 3196 6623 (by decide +kernel) cross686
theorem h687 : Hit 39 (30) := verified 39 (30) 5815 119 119 2904 6513 (by decide +kernel) cross687
theorem h688 : Hit 39 (32) := verified 39 (32) 5656 116 116 2829 6580 (by decide +kernel) cross688
theorem h689 : Hit 39 (34) := verified 39 (34) 5914 123 123 3496 7717 (by decide +kernel) cross689
theorem h690 : Hit 39 (36) := verified 39 (36) 5790 122 122 3467 7898 (by decide +kernel) cross690
theorem h691 : Hit 39 (38) := verified 39 (38) 6122 131 131 4776 9793 (by decide +kernel) cross691
theorem h692 : Hit 39 (40) := verified 39 (40) 6232 88 87 4085 7604 (by decide +kernel) cross692
theorem h693 : Hit 39 (42) := verified 39 (42) 6486 90 89 4539 8316 (by decide +kernel) cross693
theorem h694 : Hit 39 (44) := verified 39 (44) 7052 92 91 6941 10984 (by decide +kernel) cross694
theorem h695 : Hit 41 (-34) := verified 41 (-34) 7416 162 161 14454 9021 (by decide +kernel) cross695
theorem h696 : Hit 41 (-32) := verified 41 (-32) 6376 128 128 7223 3168 (by decide +kernel) cross696
theorem h697 : Hit 41 (-30) := verified 41 (-30) 4846 91 91 4932 2243 (by decide +kernel) cross697
theorem h698 : Hit 41 (-28) := verified 41 (-28) 6024 91 91 4750 2243 (by decide +kernel) cross698
theorem h699 : Hit 41 (-24) := verified 41 (-24) 6917 92 92 4434 2267 (by decide +kernel) cross699
theorem h700 : Hit 41 (-22) := verified 41 (-22) 5103 91 91 4204 2243 (by decide +kernel) cross700
theorem h701 : Hit 41 (-20) := verified 41 (-20) 5886 115 115 5102 2843 (by decide +kernel) cross701
theorem h702 : Hit 41 (-16) := verified 41 (-16) 7187 101 101 4462 2887 (by decide +kernel) cross702
theorem h703 : Hit 41 (-14) := verified 41 (-14) 4896 91 91 3476 2243 (by decide +kernel) cross703
theorem h704 : Hit 41 (-12) := verified 41 (-12) 4102 88 88 2746 1731 (by decide +kernel) cross704
theorem h705 : Hit 41 (-10) := verified 41 (-10) 5748 90 90 2630 1771 (by decide +kernel) cross705
theorem h706 : Hit 41 (-8) := verified 41 (-8) 6233 92 92 2506 1811 (by decide +kernel) cross706
theorem h707 : Hit 41 (-6) := verified 41 (-6) 6124 93 93 2348 1831 (by decide +kernel) cross707
theorem h708 : Hit 41 (-4) := verified 41 (-4) 7870 90 90 3258 2939 (by decide +kernel) cross708
theorem h709 : Hit 41 (-2) := verified 41 (-2) 4816 91 91 2384 2243 (by decide +kernel) cross709
theorem h710 : Hit 41 (0) := verified 41 (0) 5842 109 109 2652 2693 (by decide +kernel) cross710
theorem h711 : Hit 41 (4) := verified 41 (4) 5028 91 91 2202 2607 (by decide +kernel) cross711
theorem h712 : Hit 41 (6) := verified 41 (6) 5029 91 91 2202 2789 (by decide +kernel) cross712
theorem h713 : Hit 41 (8) := verified 41 (8) 5622 113 113 2752 3697 (by decide +kernel) cross713
theorem h714 : Hit 41 (10) := verified 41 (10) 6556 92 92 2226 3187 (by decide +kernel) cross714
theorem h715 : Hit 41 (12) := verified 41 (12) 6962 116 115 8620 10041 (by decide +kernel) cross715
theorem h716 : Hit 41 (20) := verified 41 (20) 10030 109 108 20965 23166 (by decide +kernel) cross716
theorem h717 : Hit 41 (22) := verified 41 (22) 6023 129 129 4184 7063 (by decide +kernel) cross717
theorem h718 : Hit 41 (24) := verified 41 (24) 5588 116 116 2827 5652 (by decide +kernel) cross718
theorem h719 : Hit 41 (26) := verified 41 (26) 6351 128 128 4023 7392 (by decide +kernel) cross719
theorem h720 : Hit 41 (28) := verified 41 (28) 5966 127 127 3864 7461 (by decide +kernel) cross720
theorem h721 : Hit 41 (30) := verified 41 (30) 5658 118 118 2877 6458 (by decide +kernel) cross721
theorem h722 : Hit 41 (32) := verified 41 (32) 5605 116 116 2827 6580 (by decide +kernel) cross722
theorem h723 : Hit 41 (34) := verified 41 (34) 5714 120 120 3167 7288 (by decide +kernel) cross723
theorem h724 : Hit 41 (36) := verified 41 (36) 5968 127 127 3864 8477 (by decide +kernel) cross724
theorem h725 : Hit 41 (38) := verified 41 (38) 5848 126 126 3833 8662 (by decide +kernel) cross725
theorem h726 : Hit 41 (40) := verified 41 (40) 6176 91 90 3497 7138 (by decide +kernel) cross726
theorem h727 : Hit 41 (42) := verified 41 (42) 6296 88 87 4261 7956 (by decide +kernel) cross727
theorem h728 : Hit 41 (44) := verified 41 (44) 6540 90 89 4719 8676 (by decide +kernel) cross728
theorem h729 : Hit 43 (-36) := verified 43 (-36) 7966 166 165 18628 12731 (by decide +kernel) cross729
theorem h730 : Hit 43 (-34) := verified 43 (-34) 11798 164 163 42676 37177 (by decide +kernel) cross730
theorem h731 : Hit 43 (-30) := verified 43 (-30) 5113 93 93 5040 2293 (by decide +kernel) cross731
theorem h732 : Hit 43 (-28) := verified 43 (-28) 26562 267 267 15019 7586 (by decide +kernel) cross732
theorem h733 : Hit 43 (-26) := verified 43 (-26) 8780 156 155 22500 18513 (by decide +kernel) cross733
theorem h734 : Hit 43 (-22) := verified 43 (-22) 6332 146 146 7371 4202 (by decide +kernel) cross734
theorem h735 : Hit 43 (-20) := verified 43 (-20) 6064 135 135 6000 3343 (by decide +kernel) cross735
theorem h736 : Hit 43 (-18) := verified 43 (-18) 27915 123 124 6420 4231 (by decide +kernel) cross736
theorem h737 : Hit 43 (-14) := verified 43 (-14) 7972 105 105 5793 4366 (by decide +kernel) cross737
theorem h738 : Hit 43 (-12) := verified 43 (-12) 6011 94 94 3402 2317 (by decide +kernel) cross738
theorem h739 : Hit 43 (-10) := verified 43 (-10) 9048 132 131 23524 22257 (by decide +kernel) cross739
theorem h740 : Hit 43 (-8) := verified 43 (-8) 5506 114 114 3687 2818 (by decide +kernel) cross740
theorem h741 : Hit 43 (-4) := verified 43 (-4) 12568 130 130 3695 3218 (by decide +kernel) cross741
theorem h742 : Hit 43 (2) := verified 43 (2) 5030 93 93 2250 2479 (by decide +kernel) cross742
theorem h743 : Hit 43 (4) := verified 43 (4) 5029 93 93 2250 2665 (by decide +kernel) cross743
theorem h744 : Hit 43 (6) := verified 43 (6) 5411 93 93 2250 2851 (by decide +kernel) cross744
theorem h745 : Hit 43 (8) := verified 43 (8) 7715 95 95 2679 3482 (by decide +kernel) cross745
theorem h746 : Hit 43 (10) := verified 43 (10) 6536 120 119 6996 8229 (by decide +kernel) cross746
theorem h747 : Hit 43 (12) := verified 43 (12) 7843 121 120 12381 13864 (by decide +kernel) cross747
theorem h748 : Hit 43 (16) := verified 43 (16) 12882 117 116 34671 36570 (by decide +kernel) cross748
theorem h749 : Hit 43 (20) := verified 43 (20) 7898 110 109 12136 14359 (by decide +kernel) cross749
theorem h750 : Hit 43 (22) := verified 43 (22) 12469 108 107 30924 33321 (by decide +kernel) cross750
theorem h751 : Hit 43 (24) := verified 43 (24) 5813 126 126 3831 6898 (by decide +kernel) cross751
theorem h752 : Hit 43 (26) := verified 43 (26) 6403 132 132 4413 7888 (by decide +kernel) cross752
theorem h753 : Hit 43 (28) := verified 43 (28) 5804 125 125 3425 6968 (by decide +kernel) cross753
theorem h754 : Hit 43 (30) := verified 43 (30) 6020 131 131 4248 8221 (by decide +kernel) cross754
theorem h755 : Hit 43 (32) := verified 43 (32) 13412 124 124 4141 8152 (by decide +kernel) cross755
theorem h756 : Hit 43 (34) := verified 43 (34) 5656 120 120 2925 7048 (by decide +kernel) cross756
theorem h757 : Hit 43 (36) := verified 43 (36) 5766 124 124 3521 8028 (by decide +kernel) cross757
theorem h758 : Hit 43 (38) := verified 43 (38) 5762 124 124 3521 8276 (by decide +kernel) cross758
theorem h759 : Hit 43 (40) := verified 43 (40) 6663 100 99 4346 8349 (by decide +kernel) cross759
theorem h760 : Hit 43 (42) := verified 43 (42) 5970 88 87 3204 6901 (by decide +kernel) cross760
theorem h761 : Hit 43 (44) := verified 43 (44) 6338 88 87 4437 8308 (by decide +kernel) cross761
theorem h762 : Hit 45 (-28) := verified 45 (-28) 6803 163 162 10145 5654 (by decide +kernel) cross762
theorem h763 : Hit 45 (-26) := verified 45 (-26) 23666 415 414 21043 10324 (by decide +kernel) cross763
theorem h764 : Hit 45 (-22) := verified 45 (-22) 11408 154 153 28064 24743 (by decide +kernel) cross764
theorem h765 : Hit 45 (-20) := verified 45 (-20) 19562 152 151 84852 81877 (by decide +kernel) cross765
theorem h766 : Hit 45 (-16) := verified 45 (-16) 17760 119 120 35729 33854 (by decide +kernel) cross766
theorem h767 : Hit 45 (-14) := verified 45 (-14) 15630 155 154 34605 32494 (by decide +kernel) cross767
theorem h768 : Hit 45 (-12) := verified 45 (-12) 5867 127 127 4622 3143 (by decide +kernel) cross768
theorem h769 : Hit 45 (-10) := verified 45 (-10) 5568 119 119 4088 2943 (by decide +kernel) cross769
theorem h770 : Hit 45 (-8) := verified 45 (-8) 5605 120 120 3883 2968 (by decide +kernel) cross770
theorem h771 : Hit 45 (-6) := verified 45 (-6) 5605 120 120 3643 2968 (by decide +kernel) cross771
theorem h772 : Hit 45 (-4) := verified 45 (-4) 5604 120 120 3403 2968 (by decide +kernel) cross772
theorem h773 : Hit 45 (-2) := verified 45 (-2) 5610 120 120 3163 2968 (by decide +kernel) cross773
theorem h774 : Hit 45 (0) := verified 45 (0) 5610 120 120 2923 2968 (by decide +kernel) cross774
theorem h775 : Hit 45 (4) := verified 45 (4) 5689 124 124 3023 3564 (by decide +kernel) cross775
theorem h776 : Hit 45 (12) := verified 45 (12) 6614 120 119 7236 8709 (by decide +kernel) cross776
theorem h777 : Hit 45 (14) := verified 45 (14) 7633 118 117 11836 13519 (by decide +kernel) cross777
theorem h778 : Hit 45 (16) := verified 45 (16) 7093 116 115 9084 10969 (by decide +kernel) cross778
theorem h779 : Hit 45 (20) := verified 45 (20) 13004 112 111 34308 36573 (by decide +kernel) cross779
theorem h780 : Hit 45 (22) := verified 45 (22) 7950 110 109 12356 14799 (by decide +kernel) cross780
theorem h781 : Hit 45 (24) := verified 45 (24) 8560 108 107 14400 17013 (by decide +kernel) cross781
theorem h782 : Hit 45 (26) := verified 45 (26) 5864 130 130 4213 7638 (by decide +kernel) cross782
theorem h783 : Hit 45 (28) := verified 45 (28) 5856 129 129 3793 7450 (by decide +kernel) cross783
theorem h784 : Hit 45 (30) := verified 45 (30) 5704 124 124 3271 7036 (by decide +kernel) cross784
theorem h785 : Hit 45 (32) := verified 45 (32) 5814 128 128 3891 8032 (by decide +kernel) cross785
theorem h786 : Hit 45 (34) := verified 45 (34) 5764 126 126 3577 7906 (by decide +kernel) cross786
theorem h787 : Hit 45 (36) := verified 45 (36) 5714 124 124 3271 7780 (by decide +kernel) cross787
theorem h788 : Hit 45 (38) := verified 45 (38) 5842 130 130 3953 8938 (by decide +kernel) cross788
theorem h789 : Hit 45 (40) := verified 45 (40) 6155 128 128 4403 9568 (by decide +kernel) cross789
theorem h790 : Hit 45 (42) := verified 45 (42) 6116 90 89 3546 7329 (by decide +kernel) cross790
theorem h791 : Hit 45 (44) := verified 45 (44) 6884 88 87 3732 7605 (by decide +kernel) cross791
theorem h792 : Hit 47 (-28) := verified 47 (-28) 6127 139 139 7288 3443 (by decide +kernel) cross792
theorem h793 : Hit 47 (-18) := verified 47 (-18) 6472 156 156 8501 5740 (by decide +kernel) cross793
theorem h794 : Hit 47 (-14) := verified 47 (-14) 7014 148 147 11284 9273 (by decide +kernel) cross794
theorem h795 : Hit 47 (-10) := verified 47 (-10) 5652 124 124 4261 3068 (by decide +kernel) cross795
theorem h796 : Hit 47 (-8) := verified 47 (-8) 5658 124 124 4013 3068 (by decide +kernel) cross796
theorem h797 : Hit 47 (-6) := verified 47 (-6) 5678 124 124 3765 3068 (by decide +kernel) cross797
theorem h798 : Hit 47 (-4) := verified 47 (-4) 5656 124 124 3517 3068 (by decide +kernel) cross798
theorem h799 : Hit 47 (-2) := verified 47 (-2) 5662 124 124 3269 3068 (by decide +kernel) cross799
theorem h800 : Hit 47 (0) := verified 47 (0) 5662 124 124 3021 3068 (by decide +kernel) cross800
theorem h801 : Hit 47 (2) := verified 47 (2) 5686 126 126 3071 3370 (by decide +kernel) cross801
theorem h802 : Hit 47 (6) := verified 47 (6) 6018 135 135 4376 5233 (by decide +kernel) cross802
theorem h803 : Hit 47 (10) := verified 47 (10) 10955 127 126 28233 29540 (by decide +kernel) cross803
theorem h804 : Hit 47 (14) := verified 47 (14) 6650 120 119 7476 9189 (by decide +kernel) cross804
theorem h805 : Hit 47 (16) := verified 47 (16) 7684 118 117 12072 13991 (by decide +kernel) cross805
theorem h806 : Hit 47 (18) := verified 47 (18) 7422 119 118 10273 12444 (by decide +kernel) cross806
theorem h807 : Hit 47 (24) := verified 47 (24) 8026 110 109 12576 15239 (by decide +kernel) cross807
theorem h808 : Hit 47 (26) := verified 47 (26) 8460 108 107 14292 17121 (by decide +kernel) cross808
theorem h809 : Hit 47 (28) := verified 47 (28) 5922 134 134 4611 8410 (by decide +kernel) cross809
theorem h810 : Hit 47 (30) := verified 47 (30) 5756 128 128 3633 7520 (by decide +kernel) cross810
theorem h811 : Hit 47 (32) := verified 47 (32) 5782 128 128 3633 7776 (by decide +kernel) cross811
theorem h812 : Hit 47 (34) := verified 47 (34) 6690 134 134 4879 9482 (by decide +kernel) cross812
theorem h813 : Hit 47 (36) := verified 47 (36) 5828 131 131 3982 8745 (by decide +kernel) cross813
theorem h814 : Hit 47 (38) := verified 47 (38) 5766 128 128 3633 8544 (by decide +kernel) cross814
theorem h815 : Hit 47 (40) := verified 47 (40) 5900 134 134 4343 9750 (by decide +kernel) cross815
theorem h816 : Hit 47 (42) := verified 47 (42) 5868 92 91 2980 6849 (by decide +kernel) cross816
theorem h817 : Hit 47 (44) := verified 47 (44) 6016 90 89 3456 7419 (by decide +kernel) cross817
end PackedAnt

namespace PackedAnt

private theorem coverEnum24 (P : Nat → Prop)
    (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) (p4 : P 4) (p5 : P 5)
    (p6 : P 6) (p7 : P 7) (p8 : P 8) (p9 : P 9) (p10 : P 10) (p11 : P 11)
    (p12 : P 12) (p13 : P 13) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p17 : P 17)
    (p18 : P 18) (p19 : P 19) (p20 : P 20) (p21 : P 21) (p22 : P 22) (p23 : P 23)
    : ∀ k : Nat, k < 24 → P k := by
  intro k
  cases k
  · exact fun _ => p0
  rename_i k
  cases k
  · exact fun _ => p1
  rename_i k
  cases k
  · exact fun _ => p2
  rename_i k
  cases k
  · exact fun _ => p3
  rename_i k
  cases k
  · exact fun _ => p4
  rename_i k
  cases k
  · exact fun _ => p5
  rename_i k
  cases k
  · exact fun _ => p6
  rename_i k
  cases k
  · exact fun _ => p7
  rename_i k
  cases k
  · exact fun _ => p8
  rename_i k
  cases k
  · exact fun _ => p9
  rename_i k
  cases k
  · exact fun _ => p10
  rename_i k
  cases k
  · exact fun _ => p11
  rename_i k
  cases k
  · exact fun _ => p12
  rename_i k
  cases k
  · exact fun _ => p13
  rename_i k
  cases k
  · exact fun _ => p14
  rename_i k
  cases k
  · exact fun _ => p15
  rename_i k
  cases k
  · exact fun _ => p16
  rename_i k
  cases k
  · exact fun _ => p17
  rename_i k
  cases k
  · exact fun _ => p18
  rename_i k
  cases k
  · exact fun _ => p19
  rename_i k
  cases k
  · exact fun _ => p20
  rename_i k
  cases k
  · exact fun _ => p21
  rename_i k
  cases k
  · exact fun _ => p22
  rename_i k
  cases k
  · exact fun _ => p23
  rename_i k
  omega


private theorem coverEnum45 (P : Nat → Prop)
    (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) (p4 : P 4) (p5 : P 5)
    (p6 : P 6) (p7 : P 7) (p8 : P 8) (p9 : P 9) (p10 : P 10) (p11 : P 11)
    (p12 : P 12) (p13 : P 13) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p17 : P 17)
    (p18 : P 18) (p19 : P 19) (p20 : P 20) (p21 : P 21) (p22 : P 22) (p23 : P 23)
    (p24 : P 24) (p25 : P 25) (p26 : P 26) (p27 : P 27) (p28 : P 28) (p29 : P 29)
    (p30 : P 30) (p31 : P 31) (p32 : P 32) (p33 : P 33) (p34 : P 34) (p35 : P 35)
    (p36 : P 36) (p37 : P 37) (p38 : P 38) (p39 : P 39) (p40 : P 40) (p41 : P 41)
    (p42 : P 42) (p43 : P 43) (p44 : P 44)
    : ∀ k : Nat, k < 45 → P k := by
  intro k
  cases k
  · exact fun _ => p0
  rename_i k
  cases k
  · exact fun _ => p1
  rename_i k
  cases k
  · exact fun _ => p2
  rename_i k
  cases k
  · exact fun _ => p3
  rename_i k
  cases k
  · exact fun _ => p4
  rename_i k
  cases k
  · exact fun _ => p5
  rename_i k
  cases k
  · exact fun _ => p6
  rename_i k
  cases k
  · exact fun _ => p7
  rename_i k
  cases k
  · exact fun _ => p8
  rename_i k
  cases k
  · exact fun _ => p9
  rename_i k
  cases k
  · exact fun _ => p10
  rename_i k
  cases k
  · exact fun _ => p11
  rename_i k
  cases k
  · exact fun _ => p12
  rename_i k
  cases k
  · exact fun _ => p13
  rename_i k
  cases k
  · exact fun _ => p14
  rename_i k
  cases k
  · exact fun _ => p15
  rename_i k
  cases k
  · exact fun _ => p16
  rename_i k
  cases k
  · exact fun _ => p17
  rename_i k
  cases k
  · exact fun _ => p18
  rename_i k
  cases k
  · exact fun _ => p19
  rename_i k
  cases k
  · exact fun _ => p20
  rename_i k
  cases k
  · exact fun _ => p21
  rename_i k
  cases k
  · exact fun _ => p22
  rename_i k
  cases k
  · exact fun _ => p23
  rename_i k
  cases k
  · exact fun _ => p24
  rename_i k
  cases k
  · exact fun _ => p25
  rename_i k
  cases k
  · exact fun _ => p26
  rename_i k
  cases k
  · exact fun _ => p27
  rename_i k
  cases k
  · exact fun _ => p28
  rename_i k
  cases k
  · exact fun _ => p29
  rename_i k
  cases k
  · exact fun _ => p30
  rename_i k
  cases k
  · exact fun _ => p31
  rename_i k
  cases k
  · exact fun _ => p32
  rename_i k
  cases k
  · exact fun _ => p33
  rename_i k
  cases k
  · exact fun _ => p34
  rename_i k
  cases k
  · exact fun _ => p35
  rename_i k
  cases k
  · exact fun _ => p36
  rename_i k
  cases k
  · exact fun _ => p37
  rename_i k
  cases k
  · exact fun _ => p38
  rename_i k
  cases k
  · exact fun _ => p39
  rename_i k
  cases k
  · exact fun _ => p40
  rename_i k
  cases k
  · exact fun _ => p41
  rename_i k
  cases k
  · exact fun _ => p42
  rename_i k
  cases k
  · exact fun _ => p43
  rename_i k
  cases k
  · exact fun _ => p44
  rename_i k
  omega



private def coverX (i : Nat) : Int := 2 * (i : Int) + 1
private def coverY (j : Nat) : Int := 2 * (j : Int) - 44
private def coverGate (i j : Nat) : Bool :=
  decide (coverX i - coverY j ≤ 81 ∧
    (coverX i, coverY j) ≠ ((1,4) : Int × Int) ∧
    (0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107 : Nat).testBit (45 * i + j) = false)

private def coverCell (Hit : Int → Int → Prop) (i j : Nat) : Prop :=
  coverGate i j = true → Hit (coverX i) (coverY j)

private theorem coverExcluded {Hit : Int → Int → Prop} {i j : Nat}
    (h : coverGate i j = false) : coverCell Hit i j :=
  fun e => Bool.noConfusion (h.symm.trans e)

private theorem coverFromTable (Hit : Int → Int → Prop)
    (tab : ∀ i : Nat, i < 24 → ∀ j : Nat, j < 45 → coverCell Hit i j) :
    let mask : Nat := 0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107
  ∀ x y : Int, 0 < x → x ≤ 47 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → x.natAbs % 2 = 1 → y.natAbs % 2 = 0 → (x,y) ≠ ((1,4) : Int × Int) →
    mask.testBit (45 * (x.toNat / 2) + (y+44).toNat / 2) = false → Hit x y := by
  intro mask x y xpos xmax ymin ymax _ diff oddX evenY ne bit
  let i := x.toNat / 2
  let j := (y + 44).toNat / 2
  have ix : i < 24 := by unfold i; omega
  have jy : j < 45 := by unfold j; omega
  have ex : coverX i = x := by unfold coverX i; omega
  have ey : coverY j = y := by unfold coverY j; omega
  have gate : coverGate i j = true := by
    unfold coverGate
    apply decide_eq_true
    rw [ex, ey]
    exact ⟨diff, ne, bit⟩
  have got := tab i ix j jy gate
  rw [ex, ey] at got
  exact got


private theorem coverBand0 (Hit : Int → Int → Prop)
    (h0 : Hit 1 (-38)) (h1 : Hit 1 (-36)) (h2 : Hit 1 (-34)) (h3 : Hit 1 (-32))
    (h4 : Hit 1 (-30)) (h5 : Hit 1 (-26)) (h6 : Hit 1 (-24)) (h7 : Hit 1 (-22))
    (h8 : Hit 1 (-20)) (h9 : Hit 1 (-18)) (h10 : Hit 1 (-16)) (h11 : Hit 1 (-14))
    (h12 : Hit 1 (-12)) (h13 : Hit 1 (-10)) (h14 : Hit 1 (-8)) (h15 : Hit 1 (-6))
    (h16 : Hit 1 (-4)) (h17 : Hit 1 (-2)) (h18 : Hit 1 0) (h19 : Hit 1 2)
    (h20 : Hit 1 6) (h21 : Hit 1 8) (h22 : Hit 1 10) (h23 : Hit 1 12)
    (h24 : Hit 1 14) (h25 : Hit 1 16) (h26 : Hit 1 22) (h27 : Hit 1 24)
    (h28 : Hit 1 26) (h29 : Hit 1 28) (h30 : Hit 1 30) (h31 : Hit 1 36)
    : ∀ j : Nat, j < 45 → coverCell Hit 0 j :=
  coverEnum45 (coverCell Hit 0)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h0)
    (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun _ => h4)
    (coverExcluded (by decide +kernel)) (fun _ => h5) (fun _ => h6) (fun _ => h7)
    (fun _ => h8) (fun _ => h9) (fun _ => h10) (fun _ => h11)
    (fun _ => h12) (fun _ => h13) (fun _ => h14) (fun _ => h15)
    (fun _ => h16) (fun _ => h17) (fun _ => h18) (fun _ => h19)
    (coverExcluded (by decide +kernel)) (fun _ => h20) (fun _ => h21) (fun _ => h22)
    (fun _ => h23) (fun _ => h24) (fun _ => h25) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h26) (fun _ => h27) (fun _ => h28)
    (fun _ => h29) (fun _ => h30) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h31) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand1 (Hit : Int → Int → Prop)
    (h32 : Hit 3 (-36)) (h33 : Hit 3 (-34)) (h34 : Hit 3 (-32)) (h35 : Hit 3 (-30))
    (h36 : Hit 3 (-28)) (h37 : Hit 3 (-26)) (h38 : Hit 3 (-24)) (h39 : Hit 3 (-22))
    (h40 : Hit 3 (-20)) (h41 : Hit 3 (-18)) (h42 : Hit 3 (-16)) (h43 : Hit 3 (-14))
    (h44 : Hit 3 (-12)) (h45 : Hit 3 (-10)) (h46 : Hit 3 (-8)) (h47 : Hit 3 (-6))
    (h48 : Hit 3 (-4)) (h49 : Hit 3 (-2)) (h50 : Hit 3 0) (h51 : Hit 3 2)
    (h52 : Hit 3 4) (h53 : Hit 3 6) (h54 : Hit 3 8) (h55 : Hit 3 10)
    (h56 : Hit 3 12) (h57 : Hit 3 14) (h58 : Hit 3 16) (h59 : Hit 3 18)
    (h60 : Hit 3 22) (h61 : Hit 3 24) (h62 : Hit 3 26) (h63 : Hit 3 28)
    (h64 : Hit 3 30) (h65 : Hit 3 32) (h66 : Hit 3 34)
    : ∀ j : Nat, j < 45 → coverCell Hit 1 j :=
  coverEnum45 (coverCell Hit 1)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h32) (fun _ => h33) (fun _ => h34) (fun _ => h35)
    (fun _ => h36) (fun _ => h37) (fun _ => h38) (fun _ => h39)
    (fun _ => h40) (fun _ => h41) (fun _ => h42) (fun _ => h43)
    (fun _ => h44) (fun _ => h45) (fun _ => h46) (fun _ => h47)
    (fun _ => h48) (fun _ => h49) (fun _ => h50) (fun _ => h51)
    (fun _ => h52) (fun _ => h53) (fun _ => h54) (fun _ => h55)
    (fun _ => h56) (fun _ => h57) (fun _ => h58) (fun _ => h59)
    (coverExcluded (by decide +kernel)) (fun _ => h60) (fun _ => h61) (fun _ => h62)
    (fun _ => h63) (fun _ => h64) (fun _ => h65) (fun _ => h66)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand2 (Hit : Int → Int → Prop)
    (h67 : Hit 5 (-40)) (h68 : Hit 5 (-38)) (h69 : Hit 5 (-36)) (h70 : Hit 5 (-34))
    (h71 : Hit 5 (-32)) (h72 : Hit 5 (-30)) (h73 : Hit 5 (-28)) (h74 : Hit 5 (-26))
    (h75 : Hit 5 (-24)) (h76 : Hit 5 (-22)) (h77 : Hit 5 (-20)) (h78 : Hit 5 (-18))
    (h79 : Hit 5 (-16)) (h80 : Hit 5 (-14)) (h81 : Hit 5 (-12)) (h82 : Hit 5 (-10))
    (h83 : Hit 5 (-8)) (h84 : Hit 5 (-6)) (h85 : Hit 5 (-4)) (h86 : Hit 5 (-2))
    (h87 : Hit 5 0) (h88 : Hit 5 2) (h89 : Hit 5 4) (h90 : Hit 5 6)
    (h91 : Hit 5 8) (h92 : Hit 5 10) (h93 : Hit 5 12) (h94 : Hit 5 14)
    (h95 : Hit 5 16) (h96 : Hit 5 18) (h97 : Hit 5 20) (h98 : Hit 5 22)
    (h99 : Hit 5 24) (h100 : Hit 5 26) (h101 : Hit 5 28) (h102 : Hit 5 30)
    (h103 : Hit 5 32) (h104 : Hit 5 34) (h105 : Hit 5 36)
    : ∀ j : Nat, j < 45 → coverCell Hit 2 j :=
  coverEnum45 (coverCell Hit 2)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h67) (fun _ => h68)
    (fun _ => h69) (fun _ => h70) (fun _ => h71) (fun _ => h72)
    (fun _ => h73) (fun _ => h74) (fun _ => h75) (fun _ => h76)
    (fun _ => h77) (fun _ => h78) (fun _ => h79) (fun _ => h80)
    (fun _ => h81) (fun _ => h82) (fun _ => h83) (fun _ => h84)
    (fun _ => h85) (fun _ => h86) (fun _ => h87) (fun _ => h88)
    (fun _ => h89) (fun _ => h90) (fun _ => h91) (fun _ => h92)
    (fun _ => h93) (fun _ => h94) (fun _ => h95) (fun _ => h96)
    (fun _ => h97) (fun _ => h98) (fun _ => h99) (fun _ => h100)
    (fun _ => h101) (fun _ => h102) (fun _ => h103) (fun _ => h104)
    (fun _ => h105) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand3 (Hit : Int → Int → Prop)
    (h106 : Hit 7 (-42)) (h107 : Hit 7 (-36)) (h108 : Hit 7 (-34)) (h109 : Hit 7 (-32))
    (h110 : Hit 7 (-28)) (h111 : Hit 7 (-26)) (h112 : Hit 7 (-24)) (h113 : Hit 7 (-22))
    (h114 : Hit 7 (-20)) (h115 : Hit 7 (-18)) (h116 : Hit 7 (-16)) (h117 : Hit 7 (-14))
    (h118 : Hit 7 (-12)) (h119 : Hit 7 (-10)) (h120 : Hit 7 (-8)) (h121 : Hit 7 (-6))
    (h122 : Hit 7 (-4)) (h123 : Hit 7 (-2)) (h124 : Hit 7 0) (h125 : Hit 7 2)
    (h126 : Hit 7 4) (h127 : Hit 7 6) (h128 : Hit 7 8) (h129 : Hit 7 10)
    (h130 : Hit 7 12) (h131 : Hit 7 14) (h132 : Hit 7 16) (h133 : Hit 7 18)
    (h134 : Hit 7 20) (h135 : Hit 7 22) (h136 : Hit 7 24) (h137 : Hit 7 26)
    (h138 : Hit 7 28) (h139 : Hit 7 30) (h140 : Hit 7 32)
    : ∀ j : Nat, j < 45 → coverCell Hit 3 j :=
  coverEnum45 (coverCell Hit 3)
    (coverExcluded (by decide +kernel)) (fun _ => h106) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h107) (fun _ => h108) (fun _ => h109) (coverExcluded (by decide +kernel))
    (fun _ => h110) (fun _ => h111) (fun _ => h112) (fun _ => h113)
    (fun _ => h114) (fun _ => h115) (fun _ => h116) (fun _ => h117)
    (fun _ => h118) (fun _ => h119) (fun _ => h120) (fun _ => h121)
    (fun _ => h122) (fun _ => h123) (fun _ => h124) (fun _ => h125)
    (fun _ => h126) (fun _ => h127) (fun _ => h128) (fun _ => h129)
    (fun _ => h130) (fun _ => h131) (fun _ => h132) (fun _ => h133)
    (fun _ => h134) (fun _ => h135) (fun _ => h136) (fun _ => h137)
    (fun _ => h138) (fun _ => h139) (fun _ => h140) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand4 (Hit : Int → Int → Prop)
    (h141 : Hit 9 (-38)) (h142 : Hit 9 (-36)) (h143 : Hit 9 (-34)) (h144 : Hit 9 (-32))
    (h145 : Hit 9 (-30)) (h146 : Hit 9 (-28)) (h147 : Hit 9 (-26)) (h148 : Hit 9 (-24))
    (h149 : Hit 9 (-22)) (h150 : Hit 9 (-20)) (h151 : Hit 9 (-16)) (h152 : Hit 9 (-14))
    (h153 : Hit 9 (-12)) (h154 : Hit 9 (-10)) (h155 : Hit 9 (-8)) (h156 : Hit 9 (-6))
    (h157 : Hit 9 (-2)) (h158 : Hit 9 0) (h159 : Hit 9 4) (h160 : Hit 9 6)
    (h161 : Hit 9 8) (h162 : Hit 9 10) (h163 : Hit 9 12) (h164 : Hit 9 14)
    (h165 : Hit 9 16) (h166 : Hit 9 18) (h167 : Hit 9 22) (h168 : Hit 9 24)
    (h169 : Hit 9 26) (h170 : Hit 9 28) (h171 : Hit 9 30) (h172 : Hit 9 32)
    : ∀ j : Nat, j < 45 → coverCell Hit 4 j :=
  coverEnum45 (coverCell Hit 4)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h141)
    (fun _ => h142) (fun _ => h143) (fun _ => h144) (fun _ => h145)
    (fun _ => h146) (fun _ => h147) (fun _ => h148) (fun _ => h149)
    (fun _ => h150) (coverExcluded (by decide +kernel)) (fun _ => h151) (fun _ => h152)
    (fun _ => h153) (fun _ => h154) (fun _ => h155) (fun _ => h156)
    (coverExcluded (by decide +kernel)) (fun _ => h157) (fun _ => h158) (coverExcluded (by decide +kernel))
    (fun _ => h159) (fun _ => h160) (fun _ => h161) (fun _ => h162)
    (fun _ => h163) (fun _ => h164) (fun _ => h165) (fun _ => h166)
    (coverExcluded (by decide +kernel)) (fun _ => h167) (fun _ => h168) (fun _ => h169)
    (fun _ => h170) (fun _ => h171) (fun _ => h172) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand5 (Hit : Int → Int → Prop)
    (h173 : Hit 11 (-42)) (h174 : Hit 11 (-40)) (h175 : Hit 11 (-38)) (h176 : Hit 11 (-36))
    (h177 : Hit 11 (-34)) (h178 : Hit 11 (-32)) (h179 : Hit 11 (-30)) (h180 : Hit 11 (-28))
    (h181 : Hit 11 (-26)) (h182 : Hit 11 (-24)) (h183 : Hit 11 (-22)) (h184 : Hit 11 (-20))
    (h185 : Hit 11 (-18)) (h186 : Hit 11 (-16)) (h187 : Hit 11 (-14)) (h188 : Hit 11 (-12))
    (h189 : Hit 11 (-10)) (h190 : Hit 11 (-8)) (h191 : Hit 11 (-6)) (h192 : Hit 11 (-4))
    (h193 : Hit 11 (-2)) (h194 : Hit 11 0) (h195 : Hit 11 2) (h196 : Hit 11 4)
    (h197 : Hit 11 6) (h198 : Hit 11 8) (h199 : Hit 11 10) (h200 : Hit 11 12)
    (h201 : Hit 11 14) (h202 : Hit 11 16) (h203 : Hit 11 18) (h204 : Hit 11 20)
    (h205 : Hit 11 22) (h206 : Hit 11 24) (h207 : Hit 11 26) (h208 : Hit 11 28)
    (h209 : Hit 11 30) (h210 : Hit 11 32) (h211 : Hit 11 34)
    : ∀ j : Nat, j < 45 → coverCell Hit 5 j :=
  coverEnum45 (coverCell Hit 5)
    (coverExcluded (by decide +kernel)) (fun _ => h173) (fun _ => h174) (fun _ => h175)
    (fun _ => h176) (fun _ => h177) (fun _ => h178) (fun _ => h179)
    (fun _ => h180) (fun _ => h181) (fun _ => h182) (fun _ => h183)
    (fun _ => h184) (fun _ => h185) (fun _ => h186) (fun _ => h187)
    (fun _ => h188) (fun _ => h189) (fun _ => h190) (fun _ => h191)
    (fun _ => h192) (fun _ => h193) (fun _ => h194) (fun _ => h195)
    (fun _ => h196) (fun _ => h197) (fun _ => h198) (fun _ => h199)
    (fun _ => h200) (fun _ => h201) (fun _ => h202) (fun _ => h203)
    (fun _ => h204) (fun _ => h205) (fun _ => h206) (fun _ => h207)
    (fun _ => h208) (fun _ => h209) (fun _ => h210) (fun _ => h211)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand6 (Hit : Int → Int → Prop)
    (h212 : Hit 13 (-42)) (h213 : Hit 13 (-40)) (h214 : Hit 13 (-38)) (h215 : Hit 13 (-36))
    (h216 : Hit 13 (-32)) (h217 : Hit 13 (-30)) (h218 : Hit 13 (-26)) (h219 : Hit 13 (-24))
    (h220 : Hit 13 (-22)) (h221 : Hit 13 (-20)) (h222 : Hit 13 (-16)) (h223 : Hit 13 (-14))
    (h224 : Hit 13 (-12)) (h225 : Hit 13 (-10)) (h226 : Hit 13 (-8)) (h227 : Hit 13 (-6))
    (h228 : Hit 13 (-4)) (h229 : Hit 13 (-2)) (h230 : Hit 13 0) (h231 : Hit 13 2)
    (h232 : Hit 13 4) (h233 : Hit 13 6) (h234 : Hit 13 8) (h235 : Hit 13 10)
    (h236 : Hit 13 12) (h237 : Hit 13 14) (h238 : Hit 13 16) (h239 : Hit 13 18)
    (h240 : Hit 13 20) (h241 : Hit 13 22) (h242 : Hit 13 24) (h243 : Hit 13 26)
    (h244 : Hit 13 28) (h245 : Hit 13 32)
    : ∀ j : Nat, j < 45 → coverCell Hit 6 j :=
  coverEnum45 (coverCell Hit 6)
    (coverExcluded (by decide +kernel)) (fun _ => h212) (fun _ => h213) (fun _ => h214)
    (fun _ => h215) (coverExcluded (by decide +kernel)) (fun _ => h216) (fun _ => h217)
    (coverExcluded (by decide +kernel)) (fun _ => h218) (fun _ => h219) (fun _ => h220)
    (fun _ => h221) (coverExcluded (by decide +kernel)) (fun _ => h222) (fun _ => h223)
    (fun _ => h224) (fun _ => h225) (fun _ => h226) (fun _ => h227)
    (fun _ => h228) (fun _ => h229) (fun _ => h230) (fun _ => h231)
    (fun _ => h232) (fun _ => h233) (fun _ => h234) (fun _ => h235)
    (fun _ => h236) (fun _ => h237) (fun _ => h238) (fun _ => h239)
    (fun _ => h240) (fun _ => h241) (fun _ => h242) (fun _ => h243)
    (fun _ => h244) (coverExcluded (by decide +kernel)) (fun _ => h245) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand7 (Hit : Int → Int → Prop)
    (h246 : Hit 15 (-40)) (h247 : Hit 15 (-38)) (h248 : Hit 15 (-36)) (h249 : Hit 15 (-34))
    (h250 : Hit 15 (-32)) (h251 : Hit 15 (-30)) (h252 : Hit 15 (-28)) (h253 : Hit 15 (-26))
    (h254 : Hit 15 (-24)) (h255 : Hit 15 (-20)) (h256 : Hit 15 (-18)) (h257 : Hit 15 (-16))
    (h258 : Hit 15 (-14)) (h259 : Hit 15 (-12)) (h260 : Hit 15 (-10)) (h261 : Hit 15 (-8))
    (h262 : Hit 15 (-6)) (h263 : Hit 15 (-4)) (h264 : Hit 15 (-2)) (h265 : Hit 15 0)
    (h266 : Hit 15 2) (h267 : Hit 15 4) (h268 : Hit 15 6) (h269 : Hit 15 8)
    (h270 : Hit 15 10) (h271 : Hit 15 12) (h272 : Hit 15 14) (h273 : Hit 15 16)
    (h274 : Hit 15 18) (h275 : Hit 15 20) (h276 : Hit 15 22) (h277 : Hit 15 24)
    (h278 : Hit 15 26) (h279 : Hit 15 30)
    : ∀ j : Nat, j < 45 → coverCell Hit 7 j :=
  coverEnum45 (coverCell Hit 7)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h246) (fun _ => h247)
    (fun _ => h248) (fun _ => h249) (fun _ => h250) (fun _ => h251)
    (fun _ => h252) (fun _ => h253) (fun _ => h254) (coverExcluded (by decide +kernel))
    (fun _ => h255) (fun _ => h256) (fun _ => h257) (fun _ => h258)
    (fun _ => h259) (fun _ => h260) (fun _ => h261) (fun _ => h262)
    (fun _ => h263) (fun _ => h264) (fun _ => h265) (fun _ => h266)
    (fun _ => h267) (fun _ => h268) (fun _ => h269) (fun _ => h270)
    (fun _ => h271) (fun _ => h272) (fun _ => h273) (fun _ => h274)
    (fun _ => h275) (fun _ => h276) (fun _ => h277) (fun _ => h278)
    (coverExcluded (by decide +kernel)) (fun _ => h279) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand8 (Hit : Int → Int → Prop)
    (h280 : Hit 17 (-42)) (h281 : Hit 17 (-38)) (h282 : Hit 17 (-32)) (h283 : Hit 17 (-30))
    (h284 : Hit 17 (-28)) (h285 : Hit 17 (-26)) (h286 : Hit 17 (-24)) (h287 : Hit 17 (-22))
    (h288 : Hit 17 (-20)) (h289 : Hit 17 (-18)) (h290 : Hit 17 (-16)) (h291 : Hit 17 (-14))
    (h292 : Hit 17 (-12)) (h293 : Hit 17 (-10)) (h294 : Hit 17 (-8)) (h295 : Hit 17 (-6))
    (h296 : Hit 17 (-4)) (h297 : Hit 17 (-2)) (h298 : Hit 17 0) (h299 : Hit 17 2)
    (h300 : Hit 17 4) (h301 : Hit 17 6) (h302 : Hit 17 8) (h303 : Hit 17 10)
    (h304 : Hit 17 12) (h305 : Hit 17 14) (h306 : Hit 17 16) (h307 : Hit 17 18)
    (h308 : Hit 17 20) (h309 : Hit 17 24) (h310 : Hit 17 26) (h311 : Hit 17 28)
    (h312 : Hit 17 30) (h313 : Hit 17 32)
    : ∀ j : Nat, j < 45 → coverCell Hit 8 j :=
  coverEnum45 (coverCell Hit 8)
    (coverExcluded (by decide +kernel)) (fun _ => h280) (coverExcluded (by decide +kernel)) (fun _ => h281)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h282) (fun _ => h283)
    (fun _ => h284) (fun _ => h285) (fun _ => h286) (fun _ => h287)
    (fun _ => h288) (fun _ => h289) (fun _ => h290) (fun _ => h291)
    (fun _ => h292) (fun _ => h293) (fun _ => h294) (fun _ => h295)
    (fun _ => h296) (fun _ => h297) (fun _ => h298) (fun _ => h299)
    (fun _ => h300) (fun _ => h301) (fun _ => h302) (fun _ => h303)
    (fun _ => h304) (fun _ => h305) (fun _ => h306) (fun _ => h307)
    (fun _ => h308) (coverExcluded (by decide +kernel)) (fun _ => h309) (fun _ => h310)
    (fun _ => h311) (fun _ => h312) (fun _ => h313) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand9 (Hit : Int → Int → Prop)
    (h314 : Hit 19 (-38)) (h315 : Hit 19 (-36)) (h316 : Hit 19 (-32)) (h317 : Hit 19 (-30))
    (h318 : Hit 19 (-28)) (h319 : Hit 19 (-26)) (h320 : Hit 19 (-24)) (h321 : Hit 19 (-22))
    (h322 : Hit 19 (-20)) (h323 : Hit 19 (-16)) (h324 : Hit 19 (-14)) (h325 : Hit 19 (-12))
    (h326 : Hit 19 (-8)) (h327 : Hit 19 (-6)) (h328 : Hit 19 (-4)) (h329 : Hit 19 (-2))
    (h330 : Hit 19 0) (h331 : Hit 19 2) (h332 : Hit 19 4) (h333 : Hit 19 8)
    (h334 : Hit 19 10) (h335 : Hit 19 12) (h336 : Hit 19 14) (h337 : Hit 19 16)
    (h338 : Hit 19 18) (h339 : Hit 19 20) (h340 : Hit 19 22) (h341 : Hit 19 24)
    (h342 : Hit 19 26) (h343 : Hit 19 28) (h344 : Hit 19 30) (h345 : Hit 19 32)
    (h346 : Hit 19 34)
    : ∀ j : Nat, j < 45 → coverCell Hit 9 j :=
  coverEnum45 (coverCell Hit 9)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h314)
    (fun _ => h315) (coverExcluded (by decide +kernel)) (fun _ => h316) (fun _ => h317)
    (fun _ => h318) (fun _ => h319) (fun _ => h320) (fun _ => h321)
    (fun _ => h322) (coverExcluded (by decide +kernel)) (fun _ => h323) (fun _ => h324)
    (fun _ => h325) (coverExcluded (by decide +kernel)) (fun _ => h326) (fun _ => h327)
    (fun _ => h328) (fun _ => h329) (fun _ => h330) (fun _ => h331)
    (fun _ => h332) (coverExcluded (by decide +kernel)) (fun _ => h333) (fun _ => h334)
    (fun _ => h335) (fun _ => h336) (fun _ => h337) (fun _ => h338)
    (fun _ => h339) (fun _ => h340) (fun _ => h341) (fun _ => h342)
    (fun _ => h343) (fun _ => h344) (fun _ => h345) (fun _ => h346)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand10 (Hit : Int → Int → Prop)
    (h347 : Hit 21 (-40)) (h348 : Hit 21 (-38)) (h349 : Hit 21 (-36)) (h350 : Hit 21 (-34))
    (h351 : Hit 21 (-30)) (h352 : Hit 21 (-28)) (h353 : Hit 21 (-26)) (h354 : Hit 21 (-24))
    (h355 : Hit 21 (-22)) (h356 : Hit 21 (-20)) (h357 : Hit 21 (-18)) (h358 : Hit 21 (-16))
    (h359 : Hit 21 (-14)) (h360 : Hit 21 (-12)) (h361 : Hit 21 (-10)) (h362 : Hit 21 (-8))
    (h363 : Hit 21 (-6)) (h364 : Hit 21 (-4)) (h365 : Hit 21 (-2)) (h366 : Hit 21 0)
    (h367 : Hit 21 2) (h368 : Hit 21 4) (h369 : Hit 21 6) (h370 : Hit 21 8)
    (h371 : Hit 21 10) (h372 : Hit 21 12) (h373 : Hit 21 14) (h374 : Hit 21 18)
    (h375 : Hit 21 20) (h376 : Hit 21 22) (h377 : Hit 21 26) (h378 : Hit 21 28)
    (h379 : Hit 21 30) (h380 : Hit 21 32) (h381 : Hit 21 34) (h382 : Hit 21 36)
    : ∀ j : Nat, j < 45 → coverCell Hit 10 j :=
  coverEnum45 (coverCell Hit 10)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h347) (fun _ => h348)
    (fun _ => h349) (fun _ => h350) (coverExcluded (by decide +kernel)) (fun _ => h351)
    (fun _ => h352) (fun _ => h353) (fun _ => h354) (fun _ => h355)
    (fun _ => h356) (fun _ => h357) (fun _ => h358) (fun _ => h359)
    (fun _ => h360) (fun _ => h361) (fun _ => h362) (fun _ => h363)
    (fun _ => h364) (fun _ => h365) (fun _ => h366) (fun _ => h367)
    (fun _ => h368) (fun _ => h369) (fun _ => h370) (fun _ => h371)
    (fun _ => h372) (fun _ => h373) (coverExcluded (by decide +kernel)) (fun _ => h374)
    (fun _ => h375) (fun _ => h376) (coverExcluded (by decide +kernel)) (fun _ => h377)
    (fun _ => h378) (fun _ => h379) (fun _ => h380) (fun _ => h381)
    (fun _ => h382) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand11 (Hit : Int → Int → Prop)
    (h383 : Hit 23 (-40)) (h384 : Hit 23 (-36)) (h385 : Hit 23 (-32)) (h386 : Hit 23 (-26))
    (h387 : Hit 23 (-22)) (h388 : Hit 23 (-20)) (h389 : Hit 23 (-18)) (h390 : Hit 23 (-16))
    (h391 : Hit 23 (-14)) (h392 : Hit 23 (-12)) (h393 : Hit 23 (-10)) (h394 : Hit 23 (-8))
    (h395 : Hit 23 (-6)) (h396 : Hit 23 (-4)) (h397 : Hit 23 0) (h398 : Hit 23 2)
    (h399 : Hit 23 4) (h400 : Hit 23 6) (h401 : Hit 23 8) (h402 : Hit 23 10)
    (h403 : Hit 23 12) (h404 : Hit 23 14) (h405 : Hit 23 16) (h406 : Hit 23 18)
    (h407 : Hit 23 20) (h408 : Hit 23 24) (h409 : Hit 23 26) (h410 : Hit 23 32)
    (h411 : Hit 23 34) (h412 : Hit 23 36) (h413 : Hit 23 38)
    : ∀ j : Nat, j < 45 → coverCell Hit 11 j :=
  coverEnum45 (coverCell Hit 11)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h383) (coverExcluded (by decide +kernel))
    (fun _ => h384) (coverExcluded (by decide +kernel)) (fun _ => h385) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h386) (coverExcluded (by decide +kernel)) (fun _ => h387)
    (fun _ => h388) (fun _ => h389) (fun _ => h390) (fun _ => h391)
    (fun _ => h392) (fun _ => h393) (fun _ => h394) (fun _ => h395)
    (fun _ => h396) (coverExcluded (by decide +kernel)) (fun _ => h397) (fun _ => h398)
    (fun _ => h399) (fun _ => h400) (fun _ => h401) (fun _ => h402)
    (fun _ => h403) (fun _ => h404) (fun _ => h405) (fun _ => h406)
    (fun _ => h407) (coverExcluded (by decide +kernel)) (fun _ => h408) (fun _ => h409)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h410) (fun _ => h411)
    (fun _ => h412) (fun _ => h413) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand12 (Hit : Int → Int → Prop)
    (h414 : Hit 25 (-42)) (h415 : Hit 25 (-38)) (h416 : Hit 25 (-36)) (h417 : Hit 25 (-34))
    (h418 : Hit 25 (-32)) (h419 : Hit 25 (-26)) (h420 : Hit 25 (-24)) (h421 : Hit 25 (-22))
    (h422 : Hit 25 (-20)) (h423 : Hit 25 (-18)) (h424 : Hit 25 (-16)) (h425 : Hit 25 (-10))
    (h426 : Hit 25 (-8)) (h427 : Hit 25 (-6)) (h428 : Hit 25 (-4)) (h429 : Hit 25 0)
    (h430 : Hit 25 4) (h431 : Hit 25 6) (h432 : Hit 25 8) (h433 : Hit 25 10)
    (h434 : Hit 25 12) (h435 : Hit 25 14) (h436 : Hit 25 16) (h437 : Hit 25 18)
    (h438 : Hit 25 22) (h439 : Hit 25 24) (h440 : Hit 25 26) (h441 : Hit 25 28)
    (h442 : Hit 25 30) (h443 : Hit 25 32) (h444 : Hit 25 34) (h445 : Hit 25 36)
    (h446 : Hit 25 38) (h447 : Hit 25 40)
    : ∀ j : Nat, j < 45 → coverCell Hit 12 j :=
  coverEnum45 (coverCell Hit 12)
    (coverExcluded (by decide +kernel)) (fun _ => h414) (coverExcluded (by decide +kernel)) (fun _ => h415)
    (fun _ => h416) (fun _ => h417) (fun _ => h418) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h419) (fun _ => h420) (fun _ => h421)
    (fun _ => h422) (fun _ => h423) (fun _ => h424) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h425) (fun _ => h426) (fun _ => h427)
    (fun _ => h428) (coverExcluded (by decide +kernel)) (fun _ => h429) (coverExcluded (by decide +kernel))
    (fun _ => h430) (fun _ => h431) (fun _ => h432) (fun _ => h433)
    (fun _ => h434) (fun _ => h435) (fun _ => h436) (fun _ => h437)
    (coverExcluded (by decide +kernel)) (fun _ => h438) (fun _ => h439) (fun _ => h440)
    (fun _ => h441) (fun _ => h442) (fun _ => h443) (fun _ => h444)
    (fun _ => h445) (fun _ => h446) (fun _ => h447) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand13 (Hit : Int → Int → Prop)
    (h448 : Hit 27 (-38)) (h449 : Hit 27 (-36)) (h450 : Hit 27 (-34)) (h451 : Hit 27 (-32))
    (h452 : Hit 27 (-30)) (h453 : Hit 27 (-28)) (h454 : Hit 27 (-26)) (h455 : Hit 27 (-24))
    (h456 : Hit 27 (-22)) (h457 : Hit 27 (-20)) (h458 : Hit 27 (-18)) (h459 : Hit 27 (-16))
    (h460 : Hit 27 (-14)) (h461 : Hit 27 (-12)) (h462 : Hit 27 (-10)) (h463 : Hit 27 (-8))
    (h464 : Hit 27 (-6)) (h465 : Hit 27 (-4)) (h466 : Hit 27 (-2)) (h467 : Hit 27 0)
    (h468 : Hit 27 2) (h469 : Hit 27 4) (h470 : Hit 27 6) (h471 : Hit 27 8)
    (h472 : Hit 27 10) (h473 : Hit 27 12) (h474 : Hit 27 14) (h475 : Hit 27 16)
    (h476 : Hit 27 18) (h477 : Hit 27 20) (h478 : Hit 27 22) (h479 : Hit 27 24)
    (h480 : Hit 27 26) (h481 : Hit 27 34) (h482 : Hit 27 36) (h483 : Hit 27 38)
    (h484 : Hit 27 40) (h485 : Hit 27 42)
    : ∀ j : Nat, j < 45 → coverCell Hit 13 j :=
  coverEnum45 (coverCell Hit 13)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h448)
    (fun _ => h449) (fun _ => h450) (fun _ => h451) (fun _ => h452)
    (fun _ => h453) (fun _ => h454) (fun _ => h455) (fun _ => h456)
    (fun _ => h457) (fun _ => h458) (fun _ => h459) (fun _ => h460)
    (fun _ => h461) (fun _ => h462) (fun _ => h463) (fun _ => h464)
    (fun _ => h465) (fun _ => h466) (fun _ => h467) (fun _ => h468)
    (fun _ => h469) (fun _ => h470) (fun _ => h471) (fun _ => h472)
    (fun _ => h473) (fun _ => h474) (fun _ => h475) (fun _ => h476)
    (fun _ => h477) (fun _ => h478) (fun _ => h479) (fun _ => h480)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h481)
    (fun _ => h482) (fun _ => h483) (fun _ => h484) (fun _ => h485)
    (coverExcluded (by decide +kernel))

private theorem coverBand14 (Hit : Int → Int → Prop)
    (h486 : Hit 29 (-42)) (h487 : Hit 29 (-40)) (h488 : Hit 29 (-38)) (h489 : Hit 29 (-36))
    (h490 : Hit 29 (-34)) (h491 : Hit 29 (-30)) (h492 : Hit 29 (-28)) (h493 : Hit 29 (-22))
    (h494 : Hit 29 (-18)) (h495 : Hit 29 (-16)) (h496 : Hit 29 (-10)) (h497 : Hit 29 (-8))
    (h498 : Hit 29 (-6)) (h499 : Hit 29 (-4)) (h500 : Hit 29 (-2)) (h501 : Hit 29 0)
    (h502 : Hit 29 2) (h503 : Hit 29 4) (h504 : Hit 29 6) (h505 : Hit 29 8)
    (h506 : Hit 29 12) (h507 : Hit 29 14) (h508 : Hit 29 16) (h509 : Hit 29 20)
    (h510 : Hit 29 22) (h511 : Hit 29 24) (h512 : Hit 29 26) (h513 : Hit 29 28)
    (h514 : Hit 29 30) (h515 : Hit 29 32) (h516 : Hit 29 36) (h517 : Hit 29 38)
    (h518 : Hit 29 40) (h519 : Hit 29 42) (h520 : Hit 29 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 14 j :=
  coverEnum45 (coverCell Hit 14)
    (coverExcluded (by decide +kernel)) (fun _ => h486) (fun _ => h487) (fun _ => h488)
    (fun _ => h489) (fun _ => h490) (coverExcluded (by decide +kernel)) (fun _ => h491)
    (fun _ => h492) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h493)
    (coverExcluded (by decide +kernel)) (fun _ => h494) (fun _ => h495) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h496) (fun _ => h497) (fun _ => h498)
    (fun _ => h499) (fun _ => h500) (fun _ => h501) (fun _ => h502)
    (fun _ => h503) (fun _ => h504) (fun _ => h505) (coverExcluded (by decide +kernel))
    (fun _ => h506) (fun _ => h507) (fun _ => h508) (coverExcluded (by decide +kernel))
    (fun _ => h509) (fun _ => h510) (fun _ => h511) (fun _ => h512)
    (fun _ => h513) (fun _ => h514) (fun _ => h515) (coverExcluded (by decide +kernel))
    (fun _ => h516) (fun _ => h517) (fun _ => h518) (fun _ => h519)
    (fun _ => h520)

private theorem coverBand15 (Hit : Int → Int → Prop)
    (h521 : Hit 31 (-36)) (h522 : Hit 31 (-34)) (h523 : Hit 31 (-24)) (h524 : Hit 31 (-20))
    (h525 : Hit 31 (-16)) (h526 : Hit 31 (-14)) (h527 : Hit 31 (-12)) (h528 : Hit 31 (-10))
    (h529 : Hit 31 (-8)) (h530 : Hit 31 (-6)) (h531 : Hit 31 (-4)) (h532 : Hit 31 (-2))
    (h533 : Hit 31 0) (h534 : Hit 31 2) (h535 : Hit 31 4) (h536 : Hit 31 6)
    (h537 : Hit 31 8) (h538 : Hit 31 10) (h539 : Hit 31 12) (h540 : Hit 31 14)
    (h541 : Hit 31 16) (h542 : Hit 31 18) (h543 : Hit 31 20) (h544 : Hit 31 22)
    (h545 : Hit 31 24) (h546 : Hit 31 26) (h547 : Hit 31 28) (h548 : Hit 31 30)
    (h549 : Hit 31 32) (h550 : Hit 31 34) (h551 : Hit 31 36) (h552 : Hit 31 38)
    (h553 : Hit 31 40) (h554 : Hit 31 42) (h555 : Hit 31 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 15 j :=
  coverEnum45 (coverCell Hit 15)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h521) (fun _ => h522) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h523) (coverExcluded (by decide +kernel))
    (fun _ => h524) (coverExcluded (by decide +kernel)) (fun _ => h525) (fun _ => h526)
    (fun _ => h527) (fun _ => h528) (fun _ => h529) (fun _ => h530)
    (fun _ => h531) (fun _ => h532) (fun _ => h533) (fun _ => h534)
    (fun _ => h535) (fun _ => h536) (fun _ => h537) (fun _ => h538)
    (fun _ => h539) (fun _ => h540) (fun _ => h541) (fun _ => h542)
    (fun _ => h543) (fun _ => h544) (fun _ => h545) (fun _ => h546)
    (fun _ => h547) (fun _ => h548) (fun _ => h549) (fun _ => h550)
    (fun _ => h551) (fun _ => h552) (fun _ => h553) (fun _ => h554)
    (fun _ => h555)

private theorem coverBand16 (Hit : Int → Int → Prop)
    (h556 : Hit 33 (-38)) (h557 : Hit 33 (-34)) (h558 : Hit 33 (-32)) (h559 : Hit 33 (-30))
    (h560 : Hit 33 (-28)) (h561 : Hit 33 (-26)) (h562 : Hit 33 (-24)) (h563 : Hit 33 (-22))
    (h564 : Hit 33 (-18)) (h565 : Hit 33 (-12)) (h566 : Hit 33 (-8)) (h567 : Hit 33 (-6))
    (h568 : Hit 33 (-4)) (h569 : Hit 33 (-2)) (h570 : Hit 33 0) (h571 : Hit 33 4)
    (h572 : Hit 33 6) (h573 : Hit 33 8) (h574 : Hit 33 10) (h575 : Hit 33 16)
    (h576 : Hit 33 18) (h577 : Hit 33 20) (h578 : Hit 33 24) (h579 : Hit 33 26)
    (h580 : Hit 33 28) (h581 : Hit 33 30) (h582 : Hit 33 32) (h583 : Hit 33 34)
    (h584 : Hit 33 36) (h585 : Hit 33 38) (h586 : Hit 33 40) (h587 : Hit 33 42)
    (h588 : Hit 33 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 16 j :=
  coverEnum45 (coverCell Hit 16)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h556)
    (coverExcluded (by decide +kernel)) (fun _ => h557) (fun _ => h558) (fun _ => h559)
    (fun _ => h560) (fun _ => h561) (fun _ => h562) (fun _ => h563)
    (coverExcluded (by decide +kernel)) (fun _ => h564) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h565) (coverExcluded (by decide +kernel)) (fun _ => h566) (fun _ => h567)
    (fun _ => h568) (fun _ => h569) (fun _ => h570) (coverExcluded (by decide +kernel))
    (fun _ => h571) (fun _ => h572) (fun _ => h573) (fun _ => h574)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h575) (fun _ => h576)
    (fun _ => h577) (coverExcluded (by decide +kernel)) (fun _ => h578) (fun _ => h579)
    (fun _ => h580) (fun _ => h581) (fun _ => h582) (fun _ => h583)
    (fun _ => h584) (fun _ => h585) (fun _ => h586) (fun _ => h587)
    (fun _ => h588)

private theorem coverBand17 (Hit : Int → Int → Prop)
    (h589 : Hit 35 (-42)) (h590 : Hit 35 (-40)) (h591 : Hit 35 (-34)) (h592 : Hit 35 (-32))
    (h593 : Hit 35 (-30)) (h594 : Hit 35 (-26)) (h595 : Hit 35 (-24)) (h596 : Hit 35 (-22))
    (h597 : Hit 35 (-20)) (h598 : Hit 35 (-18)) (h599 : Hit 35 (-16)) (h600 : Hit 35 (-14))
    (h601 : Hit 35 (-12)) (h602 : Hit 35 (-10)) (h603 : Hit 35 (-8)) (h604 : Hit 35 (-6))
    (h605 : Hit 35 (-4)) (h606 : Hit 35 (-2)) (h607 : Hit 35 0) (h608 : Hit 35 4)
    (h609 : Hit 35 6) (h610 : Hit 35 10) (h611 : Hit 35 12) (h612 : Hit 35 14)
    (h613 : Hit 35 16) (h614 : Hit 35 20) (h615 : Hit 35 24) (h616 : Hit 35 26)
    (h617 : Hit 35 28) (h618 : Hit 35 30) (h619 : Hit 35 32) (h620 : Hit 35 36)
    (h621 : Hit 35 40) (h622 : Hit 35 42) (h623 : Hit 35 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 17 j :=
  coverEnum45 (coverCell Hit 17)
    (coverExcluded (by decide +kernel)) (fun _ => h589) (fun _ => h590) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h591) (fun _ => h592) (fun _ => h593)
    (coverExcluded (by decide +kernel)) (fun _ => h594) (fun _ => h595) (fun _ => h596)
    (fun _ => h597) (fun _ => h598) (fun _ => h599) (fun _ => h600)
    (fun _ => h601) (fun _ => h602) (fun _ => h603) (fun _ => h604)
    (fun _ => h605) (fun _ => h606) (fun _ => h607) (coverExcluded (by decide +kernel))
    (fun _ => h608) (fun _ => h609) (coverExcluded (by decide +kernel)) (fun _ => h610)
    (fun _ => h611) (fun _ => h612) (fun _ => h613) (coverExcluded (by decide +kernel))
    (fun _ => h614) (coverExcluded (by decide +kernel)) (fun _ => h615) (fun _ => h616)
    (fun _ => h617) (fun _ => h618) (fun _ => h619) (coverExcluded (by decide +kernel))
    (fun _ => h620) (coverExcluded (by decide +kernel)) (fun _ => h621) (fun _ => h622)
    (fun _ => h623)

private theorem coverBand18 (Hit : Int → Int → Prop)
    (h624 : Hit 37 (-38)) (h625 : Hit 37 (-34)) (h626 : Hit 37 (-32)) (h627 : Hit 37 (-30))
    (h628 : Hit 37 (-26)) (h629 : Hit 37 (-24)) (h630 : Hit 37 (-22)) (h631 : Hit 37 (-20))
    (h632 : Hit 37 (-18)) (h633 : Hit 37 (-16)) (h634 : Hit 37 (-14)) (h635 : Hit 37 (-12))
    (h636 : Hit 37 (-10)) (h637 : Hit 37 (-8)) (h638 : Hit 37 (-2)) (h639 : Hit 37 0)
    (h640 : Hit 37 2) (h641 : Hit 37 6) (h642 : Hit 37 8) (h643 : Hit 37 10)
    (h644 : Hit 37 14) (h645 : Hit 37 16) (h646 : Hit 37 20) (h647 : Hit 37 22)
    (h648 : Hit 37 24) (h649 : Hit 37 26) (h650 : Hit 37 28) (h651 : Hit 37 30)
    (h652 : Hit 37 32) (h653 : Hit 37 34) (h654 : Hit 37 36) (h655 : Hit 37 38)
    (h656 : Hit 37 40) (h657 : Hit 37 42) (h658 : Hit 37 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 18 j :=
  coverEnum45 (coverCell Hit 18)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h624)
    (coverExcluded (by decide +kernel)) (fun _ => h625) (fun _ => h626) (fun _ => h627)
    (coverExcluded (by decide +kernel)) (fun _ => h628) (fun _ => h629) (fun _ => h630)
    (fun _ => h631) (fun _ => h632) (fun _ => h633) (fun _ => h634)
    (fun _ => h635) (fun _ => h636) (fun _ => h637) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h638) (fun _ => h639) (fun _ => h640)
    (coverExcluded (by decide +kernel)) (fun _ => h641) (fun _ => h642) (fun _ => h643)
    (coverExcluded (by decide +kernel)) (fun _ => h644) (fun _ => h645) (coverExcluded (by decide +kernel))
    (fun _ => h646) (fun _ => h647) (fun _ => h648) (fun _ => h649)
    (fun _ => h650) (fun _ => h651) (fun _ => h652) (fun _ => h653)
    (fun _ => h654) (fun _ => h655) (fun _ => h656) (fun _ => h657)
    (fun _ => h658)

private theorem coverBand19 (Hit : Int → Int → Prop)
    (h659 : Hit 39 (-36)) (h660 : Hit 39 (-34)) (h661 : Hit 39 (-32)) (h662 : Hit 39 (-28))
    (h663 : Hit 39 (-26)) (h664 : Hit 39 (-24)) (h665 : Hit 39 (-22)) (h666 : Hit 39 (-20))
    (h667 : Hit 39 (-18)) (h668 : Hit 39 (-16)) (h669 : Hit 39 (-14)) (h670 : Hit 39 (-12))
    (h671 : Hit 39 (-10)) (h672 : Hit 39 (-8)) (h673 : Hit 39 (-6)) (h674 : Hit 39 (-4))
    (h675 : Hit 39 (-2)) (h676 : Hit 39 2) (h677 : Hit 39 6) (h678 : Hit 39 8)
    (h679 : Hit 39 10) (h680 : Hit 39 12) (h681 : Hit 39 14) (h682 : Hit 39 20)
    (h683 : Hit 39 22) (h684 : Hit 39 24) (h685 : Hit 39 26) (h686 : Hit 39 28)
    (h687 : Hit 39 30) (h688 : Hit 39 32) (h689 : Hit 39 34) (h690 : Hit 39 36)
    (h691 : Hit 39 38) (h692 : Hit 39 40) (h693 : Hit 39 42) (h694 : Hit 39 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 19 j :=
  coverEnum45 (coverCell Hit 19)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h659) (fun _ => h660) (fun _ => h661) (coverExcluded (by decide +kernel))
    (fun _ => h662) (fun _ => h663) (fun _ => h664) (fun _ => h665)
    (fun _ => h666) (fun _ => h667) (fun _ => h668) (fun _ => h669)
    (fun _ => h670) (fun _ => h671) (fun _ => h672) (fun _ => h673)
    (fun _ => h674) (fun _ => h675) (coverExcluded (by decide +kernel)) (fun _ => h676)
    (coverExcluded (by decide +kernel)) (fun _ => h677) (fun _ => h678) (fun _ => h679)
    (fun _ => h680) (fun _ => h681) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h682) (fun _ => h683) (fun _ => h684) (fun _ => h685)
    (fun _ => h686) (fun _ => h687) (fun _ => h688) (fun _ => h689)
    (fun _ => h690) (fun _ => h691) (fun _ => h692) (fun _ => h693)
    (fun _ => h694)

private theorem coverBand20 (Hit : Int → Int → Prop)
    (h695 : Hit 41 (-34)) (h696 : Hit 41 (-32)) (h697 : Hit 41 (-30)) (h698 : Hit 41 (-28))
    (h699 : Hit 41 (-24)) (h700 : Hit 41 (-22)) (h701 : Hit 41 (-20)) (h702 : Hit 41 (-16))
    (h703 : Hit 41 (-14)) (h704 : Hit 41 (-12)) (h705 : Hit 41 (-10)) (h706 : Hit 41 (-8))
    (h707 : Hit 41 (-6)) (h708 : Hit 41 (-4)) (h709 : Hit 41 (-2)) (h710 : Hit 41 0)
    (h711 : Hit 41 4) (h712 : Hit 41 6) (h713 : Hit 41 8) (h714 : Hit 41 10)
    (h715 : Hit 41 12) (h716 : Hit 41 20) (h717 : Hit 41 22) (h718 : Hit 41 24)
    (h719 : Hit 41 26) (h720 : Hit 41 28) (h721 : Hit 41 30) (h722 : Hit 41 32)
    (h723 : Hit 41 34) (h724 : Hit 41 36) (h725 : Hit 41 38) (h726 : Hit 41 40)
    (h727 : Hit 41 42) (h728 : Hit 41 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 20 j :=
  coverEnum45 (coverCell Hit 20)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h695) (fun _ => h696) (fun _ => h697)
    (fun _ => h698) (coverExcluded (by decide +kernel)) (fun _ => h699) (fun _ => h700)
    (fun _ => h701) (coverExcluded (by decide +kernel)) (fun _ => h702) (fun _ => h703)
    (fun _ => h704) (fun _ => h705) (fun _ => h706) (fun _ => h707)
    (fun _ => h708) (fun _ => h709) (fun _ => h710) (coverExcluded (by decide +kernel))
    (fun _ => h711) (fun _ => h712) (fun _ => h713) (fun _ => h714)
    (fun _ => h715) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h716) (fun _ => h717) (fun _ => h718) (fun _ => h719)
    (fun _ => h720) (fun _ => h721) (fun _ => h722) (fun _ => h723)
    (fun _ => h724) (fun _ => h725) (fun _ => h726) (fun _ => h727)
    (fun _ => h728)

private theorem coverBand21 (Hit : Int → Int → Prop)
    (h729 : Hit 43 (-36)) (h730 : Hit 43 (-34)) (h731 : Hit 43 (-30)) (h732 : Hit 43 (-28))
    (h733 : Hit 43 (-26)) (h734 : Hit 43 (-22)) (h735 : Hit 43 (-20)) (h736 : Hit 43 (-18))
    (h737 : Hit 43 (-14)) (h738 : Hit 43 (-12)) (h739 : Hit 43 (-10)) (h740 : Hit 43 (-8))
    (h741 : Hit 43 (-4)) (h742 : Hit 43 2) (h743 : Hit 43 4) (h744 : Hit 43 6)
    (h745 : Hit 43 8) (h746 : Hit 43 10) (h747 : Hit 43 12) (h748 : Hit 43 16)
    (h749 : Hit 43 20) (h750 : Hit 43 22) (h751 : Hit 43 24) (h752 : Hit 43 26)
    (h753 : Hit 43 28) (h754 : Hit 43 30) (h755 : Hit 43 32) (h756 : Hit 43 34)
    (h757 : Hit 43 36) (h758 : Hit 43 38) (h759 : Hit 43 40) (h760 : Hit 43 42)
    (h761 : Hit 43 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 21 j :=
  coverEnum45 (coverCell Hit 21)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h729) (fun _ => h730) (coverExcluded (by decide +kernel)) (fun _ => h731)
    (fun _ => h732) (fun _ => h733) (coverExcluded (by decide +kernel)) (fun _ => h734)
    (fun _ => h735) (fun _ => h736) (coverExcluded (by decide +kernel)) (fun _ => h737)
    (fun _ => h738) (fun _ => h739) (fun _ => h740) (coverExcluded (by decide +kernel))
    (fun _ => h741) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h742)
    (fun _ => h743) (fun _ => h744) (fun _ => h745) (fun _ => h746)
    (fun _ => h747) (coverExcluded (by decide +kernel)) (fun _ => h748) (coverExcluded (by decide +kernel))
    (fun _ => h749) (fun _ => h750) (fun _ => h751) (fun _ => h752)
    (fun _ => h753) (fun _ => h754) (fun _ => h755) (fun _ => h756)
    (fun _ => h757) (fun _ => h758) (fun _ => h759) (fun _ => h760)
    (fun _ => h761)

private theorem coverBand22 (Hit : Int → Int → Prop)
    (h762 : Hit 45 (-28)) (h763 : Hit 45 (-26)) (h764 : Hit 45 (-22)) (h765 : Hit 45 (-20))
    (h766 : Hit 45 (-16)) (h767 : Hit 45 (-14)) (h768 : Hit 45 (-12)) (h769 : Hit 45 (-10))
    (h770 : Hit 45 (-8)) (h771 : Hit 45 (-6)) (h772 : Hit 45 (-4)) (h773 : Hit 45 (-2))
    (h774 : Hit 45 0) (h775 : Hit 45 4) (h776 : Hit 45 12) (h777 : Hit 45 14)
    (h778 : Hit 45 16) (h779 : Hit 45 20) (h780 : Hit 45 22) (h781 : Hit 45 24)
    (h782 : Hit 45 26) (h783 : Hit 45 28) (h784 : Hit 45 30) (h785 : Hit 45 32)
    (h786 : Hit 45 34) (h787 : Hit 45 36) (h788 : Hit 45 38) (h789 : Hit 45 40)
    (h790 : Hit 45 42) (h791 : Hit 45 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 22 j :=
  coverEnum45 (coverCell Hit 22)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h762) (fun _ => h763) (coverExcluded (by decide +kernel)) (fun _ => h764)
    (fun _ => h765) (coverExcluded (by decide +kernel)) (fun _ => h766) (fun _ => h767)
    (fun _ => h768) (fun _ => h769) (fun _ => h770) (fun _ => h771)
    (fun _ => h772) (fun _ => h773) (fun _ => h774) (coverExcluded (by decide +kernel))
    (fun _ => h775) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h776) (fun _ => h777) (fun _ => h778) (coverExcluded (by decide +kernel))
    (fun _ => h779) (fun _ => h780) (fun _ => h781) (fun _ => h782)
    (fun _ => h783) (fun _ => h784) (fun _ => h785) (fun _ => h786)
    (fun _ => h787) (fun _ => h788) (fun _ => h789) (fun _ => h790)
    (fun _ => h791)

private theorem coverBand23 (Hit : Int → Int → Prop)
    (h792 : Hit 47 (-28)) (h793 : Hit 47 (-18)) (h794 : Hit 47 (-14)) (h795 : Hit 47 (-10))
    (h796 : Hit 47 (-8)) (h797 : Hit 47 (-6)) (h798 : Hit 47 (-4)) (h799 : Hit 47 (-2))
    (h800 : Hit 47 0) (h801 : Hit 47 2) (h802 : Hit 47 6) (h803 : Hit 47 10)
    (h804 : Hit 47 14) (h805 : Hit 47 16) (h806 : Hit 47 18) (h807 : Hit 47 24)
    (h808 : Hit 47 26) (h809 : Hit 47 28) (h810 : Hit 47 30) (h811 : Hit 47 32)
    (h812 : Hit 47 34) (h813 : Hit 47 36) (h814 : Hit 47 38) (h815 : Hit 47 40)
    (h816 : Hit 47 42) (h817 : Hit 47 44)
    : ∀ j : Nat, j < 45 → coverCell Hit 23 j :=
  coverEnum45 (coverCell Hit 23)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h792) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h793) (coverExcluded (by decide +kernel)) (fun _ => h794)
    (coverExcluded (by decide +kernel)) (fun _ => h795) (fun _ => h796) (fun _ => h797)
    (fun _ => h798) (fun _ => h799) (fun _ => h800) (fun _ => h801)
    (coverExcluded (by decide +kernel)) (fun _ => h802) (coverExcluded (by decide +kernel)) (fun _ => h803)
    (coverExcluded (by decide +kernel)) (fun _ => h804) (fun _ => h805) (fun _ => h806)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h807) (fun _ => h808)
    (fun _ => h809) (fun _ => h810) (fun _ => h811) (fun _ => h812)
    (fun _ => h813) (fun _ => h814) (fun _ => h815) (fun _ => h816)
    (fun _ => h817)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cover :
    let mask : Nat := 0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107
  ∀ x y : Int, 0 < x → x ≤ 47 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → x.natAbs % 2 = 1 → y.natAbs % 2 = 0 → (x,y) ≠ ((1,4) : Int × Int) →
    mask.testBit (45 * (x.toNat / 2) + (y+44).toNat / 2) = false → Hit x y :=
  coverFromTable Hit (coverEnum24 (fun i => ∀ j : Nat, j < 45 → coverCell Hit i j)
    (coverBand0 Hit h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31)
    (coverBand1 Hit h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66)
    (coverBand2 Hit h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105)
    (coverBand3 Hit h106 h107 h108 h109 h110 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127 h128 h129 h130 h131 h132 h133 h134 h135 h136 h137 h138 h139 h140)
    (coverBand4 Hit h141 h142 h143 h144 h145 h146 h147 h148 h149 h150 h151 h152 h153 h154 h155 h156 h157 h158 h159 h160 h161 h162 h163 h164 h165 h166 h167 h168 h169 h170 h171 h172)
    (coverBand5 Hit h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 h198 h199 h200 h201 h202 h203 h204 h205 h206 h207 h208 h209 h210 h211)
    (coverBand6 Hit h212 h213 h214 h215 h216 h217 h218 h219 h220 h221 h222 h223 h224 h225 h226 h227 h228 h229 h230 h231 h232 h233 h234 h235 h236 h237 h238 h239 h240 h241 h242 h243 h244 h245)
    (coverBand7 Hit h246 h247 h248 h249 h250 h251 h252 h253 h254 h255 h256 h257 h258 h259 h260 h261 h262 h263 h264 h265 h266 h267 h268 h269 h270 h271 h272 h273 h274 h275 h276 h277 h278 h279)
    (coverBand8 Hit h280 h281 h282 h283 h284 h285 h286 h287 h288 h289 h290 h291 h292 h293 h294 h295 h296 h297 h298 h299 h300 h301 h302 h303 h304 h305 h306 h307 h308 h309 h310 h311 h312 h313)
    (coverBand9 Hit h314 h315 h316 h317 h318 h319 h320 h321 h322 h323 h324 h325 h326 h327 h328 h329 h330 h331 h332 h333 h334 h335 h336 h337 h338 h339 h340 h341 h342 h343 h344 h345 h346)
    (coverBand10 Hit h347 h348 h349 h350 h351 h352 h353 h354 h355 h356 h357 h358 h359 h360 h361 h362 h363 h364 h365 h366 h367 h368 h369 h370 h371 h372 h373 h374 h375 h376 h377 h378 h379 h380 h381 h382)
    (coverBand11 Hit h383 h384 h385 h386 h387 h388 h389 h390 h391 h392 h393 h394 h395 h396 h397 h398 h399 h400 h401 h402 h403 h404 h405 h406 h407 h408 h409 h410 h411 h412 h413)
    (coverBand12 Hit h414 h415 h416 h417 h418 h419 h420 h421 h422 h423 h424 h425 h426 h427 h428 h429 h430 h431 h432 h433 h434 h435 h436 h437 h438 h439 h440 h441 h442 h443 h444 h445 h446 h447)
    (coverBand13 Hit h448 h449 h450 h451 h452 h453 h454 h455 h456 h457 h458 h459 h460 h461 h462 h463 h464 h465 h466 h467 h468 h469 h470 h471 h472 h473 h474 h475 h476 h477 h478 h479 h480 h481 h482 h483 h484 h485)
    (coverBand14 Hit h486 h487 h488 h489 h490 h491 h492 h493 h494 h495 h496 h497 h498 h499 h500 h501 h502 h503 h504 h505 h506 h507 h508 h509 h510 h511 h512 h513 h514 h515 h516 h517 h518 h519 h520)
    (coverBand15 Hit h521 h522 h523 h524 h525 h526 h527 h528 h529 h530 h531 h532 h533 h534 h535 h536 h537 h538 h539 h540 h541 h542 h543 h544 h545 h546 h547 h548 h549 h550 h551 h552 h553 h554 h555)
    (coverBand16 Hit h556 h557 h558 h559 h560 h561 h562 h563 h564 h565 h566 h567 h568 h569 h570 h571 h572 h573 h574 h575 h576 h577 h578 h579 h580 h581 h582 h583 h584 h585 h586 h587 h588)
    (coverBand17 Hit h589 h590 h591 h592 h593 h594 h595 h596 h597 h598 h599 h600 h601 h602 h603 h604 h605 h606 h607 h608 h609 h610 h611 h612 h613 h614 h615 h616 h617 h618 h619 h620 h621 h622 h623)
    (coverBand18 Hit h624 h625 h626 h627 h628 h629 h630 h631 h632 h633 h634 h635 h636 h637 h638 h639 h640 h641 h642 h643 h644 h645 h646 h647 h648 h649 h650 h651 h652 h653 h654 h655 h656 h657 h658)
    (coverBand19 Hit h659 h660 h661 h662 h663 h664 h665 h666 h667 h668 h669 h670 h671 h672 h673 h674 h675 h676 h677 h678 h679 h680 h681 h682 h683 h684 h685 h686 h687 h688 h689 h690 h691 h692 h693 h694)
    (coverBand20 Hit h695 h696 h697 h698 h699 h700 h701 h702 h703 h704 h705 h706 h707 h708 h709 h710 h711 h712 h713 h714 h715 h716 h717 h718 h719 h720 h721 h722 h723 h724 h725 h726 h727 h728)
    (coverBand21 Hit h729 h730 h731 h732 h733 h734 h735 h736 h737 h738 h739 h740 h741 h742 h743 h744 h745 h746 h747 h748 h749 h750 h751 h752 h753 h754 h755 h756 h757 h758 h759 h760 h761)
    (coverBand22 Hit h762 h763 h764 h765 h766 h767 h768 h769 h770 h771 h772 h773 h774 h775 h776 h777 h778 h779 h780 h781 h782 h783 h784 h785 h786 h787 h788 h789 h790 h791)
    (coverBand23 Hit h792 h793 h794 h795 h796 h797 h798 h799 h800 h801 h802 h803 h804 h805 h806 h807 h808 h809 h810 h811 h812 h813 h814 h815 h816 h817))

end PackedAnt

namespace PackedAnt

open OMA.S_mo_404618

def shade (b : Finset Cell) : TwoFront.Color := fun p => decide (p ∈ b)

def headOf (a : Ant) : TwoFront.Head := ⟨a.position, a.direction⟩

def stateOf (s : Configuration) : TwoFront.State :=
  ⟨shade s.black, fun i => if i then headOf s.second else headOf s.first⟩

theorem shade_toggle (b : Finset Cell) (p : Cell) :
    shade (toggle b p) = TwoFront.flip (shade b) p := by
  funext q
  by_cases h : q = p
  · subst q
    by_cases hp : p ∈ b <;> simp [shade, toggle, TwoFront.flip, hp]
  · by_cases hp : p ∈ b <;> simp [shade, toggle, TwoFront.flip, hp, h, Ne.symm h]

theorem head_move (b : Finset Cell) (a : Ant) :
    headOf (moveAnt b a) = TwoFront.advance (shade b) (headOf a) := by
  rcases a with ⟨⟨x,y⟩, ⟨u,v⟩⟩
  by_cases h : (x,y) ∈ b <;> simp [headOf, moveAnt, TwoFront.advance, shade, h, TwoFront.add]

theorem state_step (s : Configuration) :
    stateOf (step s) = TwoFront.step (stateOf s) := by
  refine (TwoFront.same_state _ _).2 ⟨?_, ?_, ?_⟩
  · change shade (toggle (toggle s.black s.first.position) s.second.position) =
      TwoFront.flip (TwoFront.flip (shade s.black) s.first.position) s.second.position
    rw [shade_toggle, shade_toggle]
  · exact head_move s.black s.first
  · exact head_move s.black s.second

theorem run_initial (p q : Cell) (m : Nat) :
    TwoFront.run (TwoFront.initial p q) m = stateOf (step^[m] (initial p q)) := by
  induction m with
  | zero =>
    refine (TwoFront.same_state _ _).2 ⟨?_, rfl, rfl⟩
    change (fun _ : Cell => false) = shade ∅
    funext z
    simp [shade]
  | succ m ih => rw [TwoFront.run, ih, Function.iterate_succ_apply', state_step]

theorem hit_oma (x y : Int) (h : Hit x y) :
    ∃ m : Nat, m ≤ 70347 ∧
      let s := step^[m] (initial (0,0) (x,y))
      s.first = ⟨s.second.position - s.second.direction, -s.second.direction⟩ := by
  obtain ⟨m, hm, hhit⟩ := h
  rw [run_initial] at hhit
  refine ⟨m, hm, ?_⟩
  have mk (a : Ant) (p d : Cell) (h : a.position = p ∧ a.direction = d) :
      a = ⟨p, d⟩ := by rw [← h.1, ← h.2]
  let s := step^[m] (initial (0,0) (x,y))
  exact mk s.first (s.second.position - s.second.direction) (-s.second.direction) hhit

end PackedAnt

theorem OMA.solution : OMA.R_mo_404618_R2_H1_R2.H1 := by
  dsimp only [OMA.R_mo_404618_R2_H1_R2.H1]
  intro x y hx hx' hy hy' hb hb' ho he hn hm
  refine PackedAnt.hit_oma x y (PackedAnt.cover x y hx hx' hy hy' hb hb' ?_ ?_ hn hm)
  · obtain ⟨k,hk⟩ := ho
    omega
  · obtain ⟨k,hk⟩ := he
    omega
