; Finite greedy augmentation, all trace lengths. Run: z3 -smt2 finite_greedy_path.smt2
; Every check refutes a negated verification condition. The final three queries
; are genuinely unbounded least-fixed-point (Horn) reachability checks.
; See finite_greedy_path.md for the exact semantic bridge and trusted inputs.
(set-logic QF_NRA)
(declare-const x Real)(declare-const y Real)(declare-const a Real)(declare-const b Real)
(declare-const c Real)(declare-const d Real)(declare-const f Real)(declare-const cs Real)
(declare-const fs Real)(declare-const r Real)(declare-const h Real)(declare-const u Real)
(declare-const p Real)(declare-const q Real)(declare-const v Real)(declare-const k Real)
(declare-const lam Real)(declare-const L0 Real)(declare-const L1 Real)(declare-const L2 Real)
(declare-const obj0 Real)(declare-const obj1 Real)(declare-const credit Real)
(define-fun pos ((t Real)) Real (ite (>= t 0) t 0))
(define-fun near ((s Real) (t Real)) Real (ite (<= s t) s t))
(define-fun G ((fee Real) (conn Real) (recip Real) (comp Real)) Real
  (+ fee (* (- conn comp) recip)))
(define-fun L ((fee Real) (conn Real) (recip Real) (comp Real)
               (Fstar Real) (root Real) (logrecip Real)) Real
  (- (G fee conn recip comp) (* Fstar root logrecip)))

(echo "1. Fractional-coverage charge per assignment x<=y.")
(push)
(assert (and (<= 0 x) (<= x y)))
(assert (not (and (<= (* x (- a b)) (* x (pos (- a b))))
                  (<= (* x (pos (- a b))) (* y (pos (- a b)))))))
(check-sat)(pop)

(echo "2. Per-site greedy stopping bound, including zero gain.")
(push)
(assert (and (>= y 0) (<= d (* r f))))
(assert (not (<= (* y d) (* r y f))))
(check-sat)(pop)

(echo "3. A newly opened site cannot increase a remaining site's benefit per customer.")
(push)
(assert (not (<= (pos (- (near a c) b)) (pos (- a b)))))
(check-sat)(pop)

(echo "4. Nonincreasing candidate ratios, with a fixed strictly positive fee.")
(push)
(assert (and (> f 0) (<= d b) (<= b (* r f))))
(assert (not (<= d (* r f))))
(check-sat)(pop)

(echo "5. Opening at its breakpoint is free in the potential; higher returns only decrease it.")
(push)
(assert (and (> h 0) (>= (* h d) f)))
(assert (not (and (<= (L (+ a f) (- b d) h cs fs q u) (L a b h cs fs q u))
                  (=> (= (* h d) f)
                      (= (L (+ a f) (- b d) h cs fs q u) (L a b h cs fs q u))))))
(check-sat)(pop)

(echo "6. A constant-prefix interval consumes at most one unit of amortized credit.")
(push)
; h,r are successive reciprocal thresholds. x=h/r. p=log h, u=log r,
; v=log q. The last assumption is precisely log(x/q)<=x/q-1 multiplied by q.
(assert (and (> h 0) (<= h r) (> r 0) (= h (* r x)) (>= fs 0) (> q 0)
             (<= (* r (- b cs)) fs) (<= (* q (- p u v)) (- x q))))
(assert (not (<= (- (L a b r cs fs q u) (L a b h cs fs q p))
                 (* fs (+ 1 (- q) (* q v))))))
(check-sat)(pop)

(echo "7. A credit is nonnegative, including the exact-zero case.")
(push)
; x=1/q and the sole analytic input here is log(1/q)=-v<=x-1.
(assert (and (> q 0) (= (* x q) 1) (<= (- v) (- x 1)) (>= fs 0)))
(assert (not (>= (* fs (+ 1 (- q) (* q v))) 0)))
(check-sat)(pop)

(echo "8. Normalize a paid or unpaid step when credit>0.")
(push)
(assert (and (> credit 0) (= (- L1 L0) (* credit x)) (= (- L2 L0) (* credit y))
             (or (= r 0) (= r 1)) (<= (- L2 L1) (* credit r))))
(assert (not (<= y (+ x r))))
(check-sat)(pop)

(echo "9. With zero credit both step kinds are nonincreasing.")
(push)
(assert (and (= credit 0) (or (= r 0) (= r 1)) (<= (- L2 L1) (* credit r))))
(assert (not (<= (- L2 L0) (- L1 L0))))
(check-sat)(pop)

(echo "10. Lift the normalized Horn invariant to the unnormalized final budget.")
(push)
; r=number of intervals used, k=permitted number. The two disjuncts are
; exactly the postconditions of the positive- and zero-credit Horn relations.
(assert (and (>= credit 0) (>= k 0)
             (or (and (> credit 0) (= (- L1 L0) (* credit x)) (<= x r) (<= r k))
                 (and (= credit 0) (<= (- L1 L0) 0)))))
(assert (not (<= L1 (+ L0 (* k credit)))))
(check-sat)(pop)

(echo "11. Endpoint cancellation yields the claimed finite-size bound exactly.")
(push)
; h=1/delta, q=delta^(-1/K), v=log q, p=log h=K*v.
; a,b are initial opening and connection costs. c,d are final costs.
(assert (and (= p (* k v)) (= credit (* fs (+ 1 (- q) (* q v))))
             (<= (L c d 1 cs fs q 0) (+ (L a b h cs fs q p) (* k credit)))))
(assert (not (<= (+ c d) (+ a (* h b) (* (- 1 h) cs) (* k (- 1 q) fs)))))
(check-sat)(pop)

(reset)
(set-logic HORN)
(set-option :fp.engine spacer)
; The definitions below denote the LEAST transition-closed relations.
; Sums is also used over flattened client/site arrays for the comparator bound.
(declare-rel Sums (Real Real))
(declare-rel BadSum ())
(declare-var v1 Real)(declare-var v2 Real)(declare-var add1 Real)(declare-var add2 Real)
(rule (Sums 0 0))
(rule (=> (and (Sums v1 v2) (<= add1 add2)) (Sums (+ v1 add1) (+ v2 add2))))
(rule (=> (and (Sums v1 v2) (> v1 v2)) BadSum))
(echo "12. Any finite sequence of componentwise LP charges satisfies the summed inequality.")
(query BadSum)

; Reached(p,n,f,b,m): normalized increment p, number n of constant-prefix
; intervals, available not-yet-opened facilities f, single terminal interval
; allowance b, and site count m. Each internal interval and its first following
; breakpoint opening are paired. Other openings (including ties) consume a
; facility but no interval; the terminal interval needs no facility.
(declare-rel Reached (Real Int Int Int Int))
(declare-rel BadPath ())
(declare-var z Real)(declare-var w Real)(declare-var n Int)(declare-var f Int)
(declare-var b Int)(declare-var m Int)
(rule (=> (>= m 0) (Reached 0 0 m 1 m)))
(rule (=> (and (Reached z n f b m) (> f 0) (<= w (+ z 1)))
          (Reached w (+ n 1) (- f 1) b m)))
(rule (=> (and (Reached z n f b m) (> b 0) (<= w (+ z 1)))
          (Reached w (+ n 1) f (- b 1) m)))
(rule (=> (and (Reached z n f b m) (> f 0) (<= w z))
          (Reached w n (- f 1) b m)))
(rule (=> (and (Reached z n f b m) (<= w z)) (Reached w n f b m)))
(rule (=> (and (Reached z n f b m)
               (or (> z (to_real n)) (> n (+ m 1)) (< f 0) (< b 0)
                   (> (+ n f b) (+ m 1)))) BadPath))
(echo "13. All finite positive-credit traces use at most m+1 intervals and obey the potential bound.")
(query BadPath)

(declare-rel ZeroCredit (Real))
(declare-rel BadZero ())
(rule (ZeroCredit 0))
(rule (=> (and (ZeroCredit z) (<= w z)) (ZeroCredit w)))
(rule (=> (and (ZeroCredit z) (> z 0)) BadZero))
(echo "14. All finite zero-credit trajectories are nonincreasing from their start.")
(query BadZero)
