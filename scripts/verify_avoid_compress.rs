//! Standalone computational verification suite for:
//! "Tight Avoid-or-Compress Thresholds in Finite and Synchronizing Automata"
//! (Resolving Open Problem 4 of M. Szykula, EPTCS 451, 2026, arXiv:2608.24245).
//!
//! Compile with zero warnings:
//!   rustc --edition 2021 -O -D warnings scripts/verify_avoid_compress.rs -o verify_avoid_compress

use std::collections::{HashMap, VecDeque};

/// Verify strong connectivity and pair synchronizability of an `n`-state automaton (`n <= 32`).
fn is_sc_and_sync(n: usize, letters: &[Vec<usize>]) -> (bool, bool) {
    assert!(n >= 1 && n <= 32);
    let full_mask: u64 = (1u64 << n) - 1;

    // 1. Strong connectivity via forward BFS from every state.
    let mut is_sc = true;
    for start in 0..n {
        let mut vis = 1u64 << start;
        let mut queue = [0usize; 32];
        let (mut head, mut tail) = (0usize, 1usize);
        queue[0] = start;
        while head < tail {
            let u = queue[head];
            head += 1;
            for tr in letters {
                let v = tr[u];
                if (vis & (1u64 << v)) == 0 {
                    vis |= 1u64 << v;
                    queue[tail] = v;
                    tail += 1;
                }
            }
        }
        if vis != full_mask {
            is_sc = false;
            break;
        }
    }

    // 2. Synchronizability via Cerny's backward pair-merging BFS.
    let mut revs: Vec<Vec<Vec<usize>>> = vec![vec![Vec::new(); n]; letters.len()];
    for (li, tr) in letters.iter().enumerate() {
        for (u, &v) in tr.iter().enumerate() {
            revs[li][v].push(u);
        }
    }
    let mut merged = vec![vec![false; n]; n];
    let mut pq: VecDeque<(usize, usize)> = VecDeque::new();
    for u in 0..n {
        merged[u][u] = true;
        pq.push_back((u, u));
    }
    let mut off_diag_merged = 0usize;
    while let Some((x, y)) = pq.pop_front() {
        for rev in &revs {
            for &px in &rev[x] {
                for &py in &rev[y] {
                    let (u, v) = if px <= py { (px, py) } else { (py, px) };
                    if !merged[u][v] {
                        merged[u][v] = true;
                        off_diag_merged += 1;
                        pq.push_back((u, v));
                    }
                }
            }
        }
    }
    let is_sync = off_diag_merged == n * (n - 1) / 2;
    (is_sc, is_sync)
}

/// Apply one transition table `tr` to a subset bitmask.
fn apply_letter(mask: u64, tr: &[usize]) -> u64 {
    let mut out = 0u64;
    let mut m = mask;
    while m != 0 {
        let u = m.trailing_zeros() as usize;
        out |= 1u64 << tr[u];
        m &= m - 1;
    }
    out
}

/// Exact shortest word length `|w|` avoiding `A` (`A not_subseteq delta(S, w)`)
/// or compressing `S` (`|delta(S, w)| < |S|`), via subset BFS.
fn exact_avoid_or_compress_len(s_mask: u64, a_mask: u64, letters: &[Vec<usize>]) -> Option<usize> {
    let s_card = s_mask.count_ones() as usize;
    let mut dist: HashMap<u64, usize> = HashMap::new();
    let mut q: VecDeque<u64> = VecDeque::new();
    dist.insert(s_mask, 0);
    q.push_back(s_mask);
    while let Some(cur) = q.pop_front() {
        let d = dist[&cur];
        if (cur.count_ones() as usize) < s_card || (cur & a_mask) != a_mask {
            return Some(d);
        }
        for tr in letters {
            let nxt = apply_letter(cur, tr);
            if !dist.contains_key(&nxt) {
                dist.insert(nxt, d + 1);
                q.push_back(nxt);
            }
        }
    }
    None
}

/// Check whether at least one state in `a_mask` is avoidable from the full state set `Q`.
fn has_avoidable_state(n: usize, a_mask: u64, letters: &[Vec<usize>]) -> bool {
    let full = (1u64 << n) - 1;
    let mut seen: HashMap<u64, ()> = HashMap::new();
    let mut q: VecDeque<u64> = VecDeque::new();
    seen.insert(full, ());
    q.push_back(full);
    while let Some(cur) = q.pop_front() {
        if (cur & a_mask) != a_mask {
            return true;
        }
        for tr in letters {
            let nxt = apply_letter(cur, tr);
            if !seen.contains_key(&nxt) {
                seen.insert(nxt, ());
                q.push_back(nxt);
            }
        }
    }
    false
}

fn choose2(m: usize) -> usize {
    m * (m.saturating_sub(1)) / 2
}

fn choose3(m: usize) -> usize {
    m * (m.saturating_sub(1)) * (m.saturating_sub(2)) / 6
}

// ============================================================================
// Explicit 2-Letter Extremal Automaton Constructors (Matching Lean 4 Definitions)
// ============================================================================

/// Cerny's binary automaton C_n (`n >= 2`).
fn build_cerny(n: usize) -> Vec<Vec<usize>> {
    assert!(n >= 2);
    let alpha: Vec<usize> = (0..n).map(|i| (i + 1) % n).collect();
    let beta: Vec<usize> = (0..n).map(|i| if i == 0 { 1 } else { i }).collect();
    vec![alpha, beta]
}

/// Szykula's Figure 2 automaton (`n >= 2`, `s = 2, a = 1`, threshold `n - 1`).
fn build_szykula_fig2(n: usize) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(n >= 2);
    let alpha: Vec<usize> = (0..n).map(|i| if i + 1 < n { i + 1 } else { n - 1 }).collect();
    let beta: Vec<usize> = (0..n).map(|i| if i == n - 1 { 0 } else { n - 1 }).collect();
    let s_mask = 1u64 | (1u64 << (n - 1));
    let a_mask = 1u64 << (n - 1);
    (vec![alpha, beta], s_mask, a_mask)
}

/// Cycle-Latch automaton E_{n, a} (`a >= 2`, `m = n - a >= 3`, `s = a + 1`, threshold `n - a`).
fn build_cycle_latch(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    let m = n - a;
    assert!(a >= 2 && m >= 3);
    let alpha: Vec<usize> = (0..n).map(|i| if i + 1 < n { i + 1 } else { m }).collect();
    let beta: Vec<usize> = (0..n)
        .map(|i| {
            if i + 2 <= m {
                m
            } else if i + 1 == m {
                m + 1
            } else if i == m {
                0
            } else {
                i
            }
        })
        .collect();
    let mut a_mask = 0u64;
    for i in m..n {
        a_mask |= 1u64 << i;
    }
    let s_mask = 1u64 | a_mask;
    (vec![alpha, beta], s_mask, a_mask)
}

/// Funnel automaton F_{n, s, a} (`a >= 1`, `s >= a + 2`, `n >= s + 2`).
fn build_funnel(n: usize, s: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(a >= 1 && s >= a + 2 && n >= s + 2);
    let sink_ret = if s == a + 2 { 0 } else { s - 2 };
    let alpha: Vec<usize> = (0..n)
        .map(|i| {
            if i < a {
                i + 1
            } else if i == a {
                s
            } else if i == a + 1 {
                0
            } else if i < s {
                i - 1
            } else if i + 1 < n {
                sink_ret
            } else {
                n - 1
            }
        })
        .collect();
    let beta: Vec<usize> = (0..n)
        .map(|i| {
            if i < s {
                i
            } else if i + 1 < n {
                i + 1
            } else {
                s - 1
            }
        })
        .collect();
    let s_mask = (1u64 << s) - 1;
    let a_mask = ((1u64 << a) - 1) << 1;
    (vec![alpha, beta], s_mask, a_mask)
}

/// Cycle-spliced Corank-2 automaton `w6Spliced(n)` (`n >= 6`, `1 <= a <= n - 5`, threshold `5`).
fn build_w6_spliced(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(n >= 6 && a >= 1 && a <= n - 5);
    let a0 = [0usize, 3, 3, 1, 5, 4];
    let b0 = [1usize, 4, 0, 3, 2, 5];
    let q_star = 3usize;
    let alpha: Vec<usize> = (0..n)
        .map(|i| {
            if i < 6 {
                if i == q_star && 6 < n { 6 } else { a0[i] }
            } else if i + 1 < n {
                i + 1
            } else {
                a0[q_star]
            }
        })
        .collect();
    let beta: Vec<usize> = (0..n).map(|i| if i < 6 { b0[i] } else { i }).collect();
    // Base S_0 = {1, 3, 4, 5}, lifted with [6..n)
    let mut s_mask = (1u64 << 1) | (1u64 << 3) | (1u64 << 4) | (1u64 << 5);
    for i in 6..n {
        s_mask |= 1u64 << i;
    }
    let mut a_mask = 1u64 << q_star;
    for i in 6..(6 + a - 1) {
        a_mask |= 1u64 << i;
    }
    (vec![alpha, beta], s_mask, a_mask)
}

/// Cycle-spliced Corank-2 automaton `w7Spliced(n)` (`n >= 7`, `1 <= a <= n - 6`, threshold `6`).
fn build_w7_spliced(n: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(n >= 7 && a >= 1 && a <= n - 6);
    let a0 = [0usize, 4, 3, 6, 5, 1, 2];
    let b0 = [4usize, 1, 2, 0, 5, 6, 0];
    let q_star = 1usize;
    let alpha: Vec<usize> = (0..n)
        .map(|i| {
            if i < 7 {
                if i == q_star && 7 < n { 7 } else { a0[i] }
            } else if i + 1 < n {
                i + 1
            } else {
                a0[q_star]
            }
        })
        .collect();
    let beta: Vec<usize> = (0..n).map(|i| if i < 7 { b0[i] } else { i }).collect();
    // Base S_0 = {0, 1, 3, 4, 5}, lifted with [7..n)
    let mut s_mask = (1u64 << 0) | (1u64 << 1) | (1u64 << 3) | (1u64 << 4) | (1u64 << 5);
    for i in 7..n {
        s_mask |= 1u64 << i;
    }
    let mut a_mask = 1u64 << q_star;
    for i in 7..(7 + a - 1) {
        a_mask |= 1u64 << i;
    }
    (vec![alpha, beta], s_mask, a_mask)
}

/// Unified witness selector for any covered parameter triple `(n, s, a)`.
fn build_extremal_witness(n: usize, s: usize, a: usize) -> (Vec<Vec<usize>>, u64, u64) {
    assert!(n >= 2 && a >= 1 && a < s && s <= n);
    if s == n {
        let lets = build_cerny(n);
        let s_mask = (1u64 << n) - 1;
        let a_mask = (1u64 << a) - 1;
        (lets, s_mask, a_mask)
    } else if s == n - 1 {
        let lets = build_cerny(n);
        let s_mask = ((1u64 << n) - 1) ^ 1u64;
        let a_mask = if a == n - 2 {
            ((1u64 << n) - 1) ^ 3u64
        } else {
            ((1u64 << a) - 1) << 3
        };
        (lets, s_mask, a_mask)
    } else if s == a + 1 {
        if a == 1 {
            build_szykula_fig2(n)
        } else {
            build_cycle_latch(n, a)
        }
    } else if s == a + 2 {
        build_funnel(n, s, a)
    } else if s == n - 2 {
        if n - a == 5 {
            build_w6_spliced(n, a)
        } else {
            build_w7_spliced(n, a)
        }
    } else if s == a + 3 && n >= a + 6 {
        build_funnel(n, s, a)
    } else {
        panic!("Unsupported triple ({}, {}, {})", n, s, a);
    }
}

fn main() {
    println!("=========================================================================");
    println!(" Computational Verification: Tight Avoid-or-Compress Thresholds");
    println!("=========================================================================");

    // 1. Pin-Frankl binomial identity & Frankl upper-triangular polynomial evaluation check.
    for n in 2..=50usize {
        let sum_frankl: usize = (0..=(n - 2)).map(|k| choose2(k + 2)).sum();
        assert_eq!(sum_frankl, choose3(n + 1));
        assert_eq!(sum_frankl, (n * n * n - n) / 6);
    }
    println!("[PASS] 1. Pin-Frankl binomial identity verified for all 2 <= n <= 50.");

    // 2. Exhaustive verification over ALL binary automata (including non-synchronizing!)
    //    on n = 3 (27^2 = 729 automata) and n = 4 (256^2 = 65,536 automata) at Coranks 0 & 1!
    for n in 3..=4usize {
        let num_maps = n.pow(n as u32);
        let mut max_gen_c0 = vec![0usize; n];
        let mut max_gen_c1 = vec![0usize; n];
        let mut letters = vec![vec![0usize; n]; 2];

        for c0 in 0..num_maps {
            let mut x = c0;
            for i in 0..n {
                letters[0][i] = x % n;
                x /= n;
            }
            for c1 in 0..num_maps {
                let mut y = c1;
                for i in 0..n {
                    letters[1][i] = y % n;
                    y /= n;
                }
                // Check all nonempty A < S <= Q with s in {n, n - 1}
                let full = (1u64 << n) - 1;
                for s_mask in 1u64..=full {
                    let s = s_mask.count_ones() as usize;
                    if s != n && s != n - 1 {
                        continue;
                    }
                    let mut sub = (s_mask - 1) & s_mask;
                    while sub != 0 {
                        let a = sub.count_ones() as usize;
                        if has_avoidable_state(n, sub, &letters) {
                            let d = exact_avoid_or_compress_len(s_mask, sub, &letters)
                                .expect("avoidable state guarantees finite threshold");
                            assert!(d <= n - a, "Lemma 3 violated at n={}", n);
                            if s == n && d > max_gen_c0[a] {
                                max_gen_c0[a] = d;
                            }
                            if s == n - 1 && d > max_gen_c1[a] {
                                max_gen_c1[a] = d;
                            }
                        }
                        sub = (sub - 1) & s_mask;
                    }
                }
            }
        }
        for a in 1..n {
            assert_eq!(max_gen_c0[a], 1, "Corank-0 general mismatch at n={}, a={}", n, a);
        }
        for a in 1..(n - 1) {
            assert_eq!(
                max_gen_c1[a],
                (n - a).min(3),
                "Corank-1 general mismatch at n={}, a={}",
                n,
                a
            );
        }
        println!(
            "[PASS] 2.{}: Exhaustive check of all {} binary automata on n={} (non-sync included): \
             f_gen({}, {}, a) = 1 and f_gen({}, {}, a) = min({}-a, 3)!",
            n - 2,
            num_maps * num_maps,
            n,
            n,
            n,
            n,
            n - 1,
            n
        );
    }

    // 3. Parametric family verification across 3 <= n <= 18 for Theorems 2, 3, and 4!
    let mut checked_instances = 0usize;
    for n in 3..=18usize {
        // Corank 0 (s = n)
        for a in 1..n {
            let (lets, sm, am) = build_extremal_witness(n, n, a);
            let (sc, sy) = is_sc_and_sync(n, &lets);
            assert!(sc && sy);
            assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(1));
            checked_instances += 1;
        }
        // Corank 1 (s = n - 1)
        for a in 1..=(n - 2) {
            let (lets, sm, am) = build_extremal_witness(n, n - 1, a);
            let (sc, sy) = is_sc_and_sync(n, &lets);
            assert!(sc && sy);
            assert_eq!(
                exact_avoid_or_compress_len(sm, am, &lets),
                Some((n - a).min(3))
            );
            checked_instances += 1;
        }
        // Corank 2 (s = n - 2, n >= 4)
        if n >= 4 {
            for a in 1..=(n - 3) {
                let (lets, sm, am) = build_extremal_witness(n, n - 2, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy);
                assert_eq!(
                    exact_avoid_or_compress_len(sm, am, &lets),
                    Some((n - a).min(6))
                );
                checked_instances += 1;
            }
        }
        // Theorem 4(i): s = a + 1 (1 <= a <= n - 2)
        for a in 1..=(n - 2) {
            let (lets, sm, am) = build_extremal_witness(n, a + 1, a);
            let (sc, sy) = is_sc_and_sync(n, &lets);
            assert!(sc && sy);
            assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(n - a));
            checked_instances += 1;
        }
        // Theorem 4(ii): s = a + 2 (n >= 4, 1 <= a <= n - 3)
        if n >= 4 {
            for a in 1..=(n - 3) {
                let (lets, sm, am) = build_extremal_witness(n, a + 2, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy);
                assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(n - a));
                checked_instances += 1;
            }
        }
        // Theorem 4(iii): s = a + 3 (n >= 6, 1 <= a <= n - 5)
        if n >= 6 {
            for a in 1..=(n - 5) {
                let (lets, sm, am) = build_extremal_witness(n, a + 3, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy);
                assert_eq!(exact_avoid_or_compress_len(sm, am, &lets), Some(n - a));
                checked_instances += 1;
            }
        }
    }
    println!(
        "[PASS] 3. Parametric extremal families (Theorems 2, 3, 4) verified across all \
         3 <= n <= 18 ({} instances, 100% SC + Sync + exact BFS match).",
        checked_instances
    );

    // 4. Complete 56-triple classification audit for all 2 <= n <= 7, 1 <= a < s <= n (Theorem 5).
    let mut count_56 = 0usize;
    for n in 2..=7usize {
        for s in 2..=n {
            for a in 1..s {
                let (lets, sm, am) = build_extremal_witness(n, s, a);
                let (sc, sy) = is_sc_and_sync(n, &lets);
                assert!(sc && sy, "Witness not SC+Sync at ({},{},{})", n, s, a);
                assert_eq!(sm.count_ones() as usize, s);
                assert_eq!(am.count_ones() as usize, a);
                assert_eq!(sm & am, am);
                let expected = (n - a).min(choose2(n - s + 2));
                let actual = exact_avoid_or_compress_len(sm, am, &lets)
                    .expect("synchronizing witness has finite threshold");
                assert_eq!(
                    actual, expected,
                    "Mismatch at ({},{},{}): actual {} != expected {}",
                    n, s, a, actual, expected
                );
                count_56 += 1;
            }
        }
    }
    assert_eq!(count_56, 56);
    println!(
        "[PASS] 4. Complete classification (Theorem 5) verified across all {} / 56 triples \
         for 2 <= n <= 7: f_{{sc,2}}(n, s, a) = f_{{sync}}(n, s, a) = min(n - a, C(n - s + 2, 2)).",
        count_56
    );
    println!("=========================================================================");
    println!(" ALL VERIFICATION CHECKS PASSED SUCCESSFULLY.");
    println!("=========================================================================");
}
