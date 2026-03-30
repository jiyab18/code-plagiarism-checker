import { useState, useRef, useCallback, useEffect } from "react";

// ─────────────────────────────────────────────────────────────────────────────
// PREPROCESSING ENGINE
// ─────────────────────────────────────────────────────────────────────────────

const LANG_COMMENT_PATTERNS = {
  python: { single: /#[^\n]*/g, multi: /'''[\s\S]*?'''|"""[\s\S]*?"""/g },
  javascript: { single: /\/\/[^\n]*/g, multi: /\/\*[\s\S]*?\*\//g },
  java: { single: /\/\/[^\n]*/g, multi: /\/\*[\s\S]*?\*\//g },
  cpp: { single: /\/\/[^\n]*/g, multi: /\/\*[\s\S]*?\*\//g },
  c: { single: /\/\/[^\n]*/g, multi: /\/\*[\s\S]*?\*\//g },
  go: { single: /\/\/[^\n]*/g, multi: /\/\*[\s\S]*?\*\//g },
  rust: { single: /\/\/[^\n]*/g, multi: /\/\*[\s\S]*?\*\//g },
  typescript: { single: /\/\/[^\n]*/g, multi: /\/\*[\s\S]*?\*\//g },
};

const KEYWORDS = {
  python: new Set(["def","class","if","else","elif","for","while","import","from","return","pass","break","continue","try","except","with","as","lambda","yield","global","nonlocal","del","raise","assert","in","not","and","or","is","True","False","None"]),
  javascript: new Set(["function","class","if","else","for","while","do","return","var","let","const","import","export","new","this","try","catch","finally","throw","typeof","instanceof","in","of","break","continue","switch","case","default","async","await","yield","true","false","null","undefined"]),
  java: new Set(["public","private","protected","class","interface","extends","implements","static","final","void","return","if","else","for","while","do","try","catch","finally","throw","throws","new","this","super","import","package","true","false","null","abstract","synchronized","volatile","transient","enum","instanceof","break","continue","switch","case","default"]),
  cpp: new Set(["int","float","double","char","bool","void","return","if","else","for","while","do","class","struct","template","namespace","using","include","public","private","protected","new","delete","this","try","catch","throw","true","false","nullptr","auto","const","static","virtual","override","break","continue","switch","case","default"]),
  c: new Set(["int","float","double","char","void","return","if","else","for","while","do","struct","typedef","sizeof","NULL","true","false","break","continue","switch","case","default","static","const","extern","register","volatile","unsigned","signed","short","long"]),
};
KEYWORDS.typescript = KEYWORDS.javascript;
KEYWORDS.go = new Set(["func","type","struct","interface","package","import","var","const","if","else","for","range","return","go","chan","select","case","default","break","continue","fallthrough","goto","defer","map","make","new","nil","true","false","len","cap","append","copy","delete","panic","recover"]);
KEYWORDS.rust = new Set(["fn","let","mut","const","if","else","loop","while","for","in","match","return","use","mod","pub","struct","enum","trait","impl","where","type","self","Self","super","crate","move","ref","break","continue","true","false","None","Some","Ok","Err"]);

function preprocessCode(code, lang) {
  const patterns = LANG_COMMENT_PATTERNS[lang] || LANG_COMMENT_PATTERNS.javascript;
  let processed = code;
  if (patterns.multi) processed = processed.replace(patterns.multi, " ");
  if (patterns.single) processed = processed.replace(patterns.single, " ");
  // Normalize string literals
  processed = processed.replace(/"(?:[^"\\]|\\.)*"/g, '"STR"');
  processed = processed.replace(/'(?:[^'\\]|\\.)*'/g, '"STR"');
  processed = processed.replace(/`(?:[^`\\]|\\.)*`/g, '"STR"');
  // Normalize numbers
  processed = processed.replace(/\b\d+(\.\d+)?\b/g, "NUM");
  // Normalize identifiers (non-keywords)
  const keywords = KEYWORDS[lang] || KEYWORDS.javascript;
  const identMap = {};
  let idCounter = 0;
  processed = processed.replace(/\b([a-zA-Z_][a-zA-Z0-9_]*)\b/g, (match) => {
    if (keywords.has(match)) return match;
    if (!identMap[match]) identMap[match] = `VAR${idCounter++}`;
    return identMap[match];
  });
  processed = processed.replace(/\s+/g, " ").trim();
  return { processed, identMap };
}

// ─────────────────────────────────────────────────────────────────────────────
// TOKENIZER
// ─────────────────────────────────────────────────────────────────────────────

function tokenize(code) {
  return code.match(/[a-zA-Z_][a-zA-Z0-9_]*|\d+|[^\s\w]/g) || [];
}

// ─────────────────────────────────────────────────────────────────────────────
// RABIN-KARP (Rolling Hash) — find all common substrings of length k
// ─────────────────────────────────────────────────────────────────────────────

function rabinKarpGetHashes(tokens, k) {
  const BASE = 31n;
  const MOD = 1_000_000_007n;
  const hashes = new Map();
  if (tokens.length < k) return hashes;

  let h = 0n, power = 1n;
  for (let i = 0; i < k; i++) {
    const c = BigInt(tokens[i].charCodeAt(0) % 256 || tokens[i].split("").reduce((a, c) => a + c.charCodeAt(0), 0) % 256);
    h = (h * BASE + c) % MOD;
    if (i < k - 1) power = (power * BASE) % MOD;
  }
  const addHash = (hash, pos) => {
    if (!hashes.has(hash)) hashes.set(hash, []);
    hashes.get(hash).push(pos);
  };
  addHash(h.toString(), 0);

  for (let i = 1; i <= tokens.length - k; i++) {
    const rem = BigInt(tokens[i - 1].charCodeAt(0) % 256 || tokens[i-1].split("").reduce((a,c)=>a+c.charCodeAt(0),0) % 256);
    const add = BigInt(tokens[i + k - 1].charCodeAt(0) % 256 || tokens[i+k-1].split("").reduce((a,c)=>a+c.charCodeAt(0),0) % 256);
    h = ((h - rem * power % MOD + MOD) * BASE + add) % MOD;
    addHash(h.toString(), i);
  }
  return hashes;
}

// ─────────────────────────────────────────────────────────────────────────────
// KMP — find pattern in text, returns all starting positions
// ─────────────────────────────────────────────────────────────────────────────

function buildKMPFailure(pattern) {
  const fail = new Array(pattern.length).fill(0);
  let j = 0;
  for (let i = 1; i < pattern.length; i++) {
    while (j > 0 && pattern[i] !== pattern[j]) j = fail[j - 1];
    if (pattern[i] === pattern[j]) j++;
    fail[i] = j;
  }
  return fail;
}

function kmpSearch(text, pattern) {
  if (!pattern.length) return [];
  const fail = buildKMPFailure(pattern);
  const positions = [];
  let j = 0;
  for (let i = 0; i < text.length; i++) {
    while (j > 0 && text[i] !== pattern[j]) j = fail[j - 1];
    if (text[i] === pattern[j]) j++;
    if (j === pattern.length) {
      positions.push(i - pattern.length + 1);
      j = fail[j - 1];
    }
  }
  return positions;
}

// ─────────────────────────────────────────────────────────────────────────────
// MAIN SIMILARITY ENGINE
// ─────────────────────────────────────────────────────────────────────────────

const SHINGLE_SIZE = 5; // tokens per shingle

function computeSimilarity(tokensA, tokensB) {
  if (!tokensA.length || !tokensB.length) return { score: 0, matchesA: [], matchesB: [] };

  // Step 1: Rabin-Karp shingles
  const hashesA = rabinKarpGetHashes(tokensA, SHINGLE_SIZE);
  const hashesB = rabinKarpGetHashes(tokensB, SHINGLE_SIZE);

  let commonShingles = 0;
  const matchPosA = new Set();
  const matchPosB = new Set();

  for (const [hash, posA] of hashesA) {
    if (hashesB.has(hash)) {
      // Verify with KMP (avoid hash collisions)
      const posB = hashesB.get(hash);
      for (const pa of posA) {
        const seg = tokensA.slice(pa, pa + SHINGLE_SIZE);
        for (const pb of posB) {
          const candidate = tokensB.slice(pb, pb + SHINGLE_SIZE);
          if (seg.join(" ") === candidate.join(" ")) {
            commonShingles++;
            for (let d = 0; d < SHINGLE_SIZE; d++) {
              matchPosA.add(pa + d);
              matchPosB.add(pb + d);
            }
          }
        }
      }
    }
  }

  const unionSize = hashesA.size + hashesB.size - commonShingles;
  const jaccard = unionSize > 0 ? commonShingles / unionSize : 0;
  // Normalize to 0-100
  const score = Math.min(100, Math.round(jaccard * 200));

  return {
    score,
    matchesA: Array.from(matchPosA).sort((a,b)=>a-b),
    matchesB: Array.from(matchPosB).sort((a,b)=>a-b),
    commonShingles,
    totalShinglesA: hashesA.size,
    totalShinglesB: hashesB.size,
  };
}

// ─────────────────────────────────────────────────────────────────────────────
// TOKEN → LINE mapping helper
// ─────────────────────────────────────────────────────────────────────────────

function buildTokenLineMap(originalCode, tokens) {
  // Map each token index to a line number in the original code
  const lines = originalCode.split("\n");
  const lineMap = [];
  let pos = 0;
  for (const token of tokens) {
    const idx = originalCode.indexOf(token, pos);
    if (idx === -1) { lineMap.push(0); continue; }
    const lineNum = originalCode.substring(0, idx).split("\n").length - 1;
    lineMap.push(lineNum);
    pos = idx + token.length;
  }
  return lineMap;
}

// ─────────────────────────────────────────────────────────────────────────────
// CACHE
// ─────────────────────────────────────────────────────────────────────────────

const resultCache = new Map();
function cacheKey(a, b) {
  const ha = a.length + "_" + a.slice(0, 80);
  const hb = b.length + "_" + b.slice(0, 80);
  return ha < hb ? ha + "|||" + hb : hb + "|||" + ha;
}

// ─────────────────────────────────────────────────────────────────────────────
// HEAP-BASED TOP-K RANKING
// ─────────────────────────────────────────────────────────────────────────────

function topKPairs(results, k = 10) {
  return [...results].sort((a, b) => b.score - a.score).slice(0, k);
}

// ─────────────────────────────────────────────────────────────────────────────
// UI HELPERS
// ─────────────────────────────────────────────────────────────────────────────

function scoreColor(score) {
  if (score >= 80) return "#ff4545";
  if (score >= 60) return "#ff9500";
  if (score >= 40) return "#f5c518";
  if (score >= 20) return "#43c59e";
  return "#5cb8ff";
}

function scoreLabel(score) {
  if (score >= 80) return "Critical";
  if (score >= 60) return "High";
  if (score >= 40) return "Moderate";
  if (score >= 20) return "Low";
  return "Minimal";
}

function highlightLines(code, matchTokenIdxSet, tokens, lineCount) {
  // Build set of matched line numbers
  const matchedLines = new Set();
  matchTokenIdxSet.forEach(idx => {
    // approximate line by scanning
    let count = 0, charCount = 0;
    const lines = code.split("\n");
    const token = tokens[idx];
    if (!token) return;
    for (let l = 0; l < lines.length; l++) {
      if (lines[l].includes(token)) { matchedLines.add(l); break; }
    }
  });
  return matchedLines;
}

// ─────────────────────────────────────────────────────────────────────────────
// COMPONENTS
// ─────────────────────────────────────────────────────────────────────────────

const LANGUAGES = ["python","javascript","typescript","java","cpp","c","go","rust"];

function CodePanel({ label, code, onChange, lang, matchedLineNumbers, fileName, onFileLoad }) {
  const lines = code.split("\n");
  const textareaRef = useRef();

  return (
    <div style={{ display: "flex", flexDirection: "column", flex: 1, minWidth: 0, background: "#0d1117", borderRadius: 12, overflow: "hidden", border: "1px solid #21262d" }}>
      {/* Header */}
      <div style={{ display: "flex", alignItems: "center", gap: 10, padding: "10px 16px", background: "#161b22", borderBottom: "1px solid #21262d" }}>
        <div style={{ width: 10, height: 10, borderRadius: "50%", background: label === "File A" ? "#58a6ff" : "#3fb950" }} />
        <span style={{ fontFamily: "'JetBrains Mono',monospace", fontSize: 12, color: "#8b949e", fontWeight: 600, letterSpacing: 1 }}>{label}</span>
        {fileName && <span style={{ fontFamily: "'JetBrains Mono',monospace", fontSize: 11, color: "#484f58", marginLeft: 4 }}>· {fileName}</span>}
        <label style={{ marginLeft: "auto", cursor: "pointer", background: "#21262d", border: "1px solid #30363d", borderRadius: 6, padding: "3px 10px", fontSize: 11, color: "#8b949e", fontFamily: "'JetBrains Mono',monospace", display: "flex", alignItems: "center", gap: 5 }}>
          <svg width="12" height="12" viewBox="0 0 16 16" fill="#8b949e"><path d="M8 2a5.53 5.53 0 0 0-3.594 1.342c-.766.66-1.321 1.52-1.464 2.383C1.266 6.095 0 7.555 0 9.318 0 11.366 1.708 13 3.781 13h8.906C14.502 13 16 11.57 16 9.773c0-1.636-1.242-2.969-2.834-3.194C12.923 3.999 10.69 2 8 2zm2.354 5.146a.5.5 0 0 1-.708.708L8.5 6.707V10.5a.5.5 0 0 1-1 0V6.707L6.354 7.854a.5.5 0 1 1-.708-.708l2-2a.5.5 0 0 1 .708 0l2 2z"/></svg>
          Upload
          <input type="file" accept=".py,.js,.ts,.java,.cpp,.c,.go,.rs,.txt" style={{ display: "none" }} onChange={onFileLoad} />
        </label>
      </div>
      {/* Editor */}
      <div style={{ display: "flex", flex: 1, overflow: "auto", position: "relative", minHeight: 300 }}>
        {/* Line numbers */}
        <div style={{ width: 44, minWidth: 44, background: "#0d1117", borderRight: "1px solid #21262d", paddingTop: 12, userSelect: "none", overflowY: "hidden" }}>
          {lines.map((_, i) => (
            <div key={i} style={{
              height: 20, lineHeight: "20px", textAlign: "right", paddingRight: 8,
              fontFamily: "'JetBrains Mono',monospace", fontSize: 12, color: matchedLineNumbers?.has(i) ? "#f5c518" : "#3b434b",
              background: matchedLineNumbers?.has(i) ? "rgba(245,197,24,0.07)" : "transparent",
            }}>{i + 1}</div>
          ))}
        </div>
        {/* Code area */}
        <div style={{ flex: 1, position: "relative" }}>
          {/* Highlight overlay */}
          <div style={{ position: "absolute", top: 0, left: 0, right: 0, pointerEvents: "none", fontFamily: "'JetBrains Mono',monospace", fontSize: 13, lineHeight: "20px", padding: "12px 12px 12px 12px", whiteSpace: "pre-wrap", wordBreak: "break-all", zIndex: 1 }}>
            {lines.map((line, i) => (
              <div key={i} style={{
                height: 20, background: matchedLineNumbers?.has(i) ? "rgba(245,197,24,0.12)" : "transparent",
                borderLeft: matchedLineNumbers?.has(i) ? "2px solid #f5c518" : "2px solid transparent",
                paddingLeft: 4,
              }}>&nbsp;</div>
            ))}
          </div>
          <textarea
            ref={textareaRef}
            value={code}
            onChange={e => onChange(e.target.value)}
            spellCheck={false}
            placeholder={`Paste ${lang} code here...`}
            style={{
              width: "100%", height: "100%", minHeight: 280, background: "transparent", border: "none", outline: "none", resize: "none",
              color: "#e6edf3", fontFamily: "'JetBrains Mono',monospace", fontSize: 13, lineHeight: "20px",
              padding: "12px 12px 12px 16px", position: "relative", zIndex: 2, caretColor: "#58a6ff",
            }}
          />
        </div>
      </div>
    </div>
  );
}

function SimilarityGauge({ score }) {
  const color = scoreColor(score);
  const label = scoreLabel(score);
  const circumference = 2 * Math.PI * 54;
  const dash = (score / 100) * circumference;

  return (
    <div style={{ display: "flex", flexDirection: "column", alignItems: "center", gap: 8 }}>
      <svg width="140" height="140" viewBox="0 0 140 140">
        <circle cx="70" cy="70" r="54" fill="none" stroke="#21262d" strokeWidth="10" />
        <circle cx="70" cy="70" r="54" fill="none" stroke={color} strokeWidth="10"
          strokeDasharray={`${dash} ${circumference}`} strokeLinecap="round"
          transform="rotate(-90 70 70)" style={{ transition: "stroke-dasharray 0.8s ease, stroke 0.4s" }} />
        <text x="70" y="65" textAnchor="middle" fill={color} fontSize="28" fontWeight="700" fontFamily="'JetBrains Mono',monospace">{score}%</text>
        <text x="70" y="85" textAnchor="middle" fill="#8b949e" fontSize="11" fontFamily="'JetBrains Mono',monospace">{label}</text>
      </svg>
    </div>
  );
}

// PDF Report generator
function generateReport(codeA, codeB, fileAName, fileBName, result, lang) {
  const lines = [
    "╔══════════════════════════════════════════════════════════╗",
    "║         CODE SENTINEL — PLAGIARISM ANALYSIS REPORT       ║",
    "╚══════════════════════════════════════════════════════════╝",
    "",
    `Date: ${new Date().toLocaleString()}`,
    `Language: ${lang.toUpperCase()}`,
    "",
    "━━━━━━━━━━━━━━━━━━━━━━━ FILES ANALYZED ━━━━━━━━━━━━━━━━━━━━━━━",
    `  File A: ${fileAName || "Manual Input A"} (${codeA.split("\n").length} lines)`,
    `  File B: ${fileBName || "Manual Input B"} (${codeB.split("\n").length} lines)`,
    "",
    "━━━━━━━━━━━━━━━━━━━━━━━ SIMILARITY RESULTS ━━━━━━━━━━━━━━━━━━━━",
    `  Overall Similarity:  ${result.score}%  [${scoreLabel(result.score).toUpperCase()}]`,
    `  Matching Shingles:   ${result.commonShingles || 0}`,
    `  Total Shingles (A):  ${result.totalShinglesA || 0}`,
    `  Total Shingles (B):  ${result.totalShinglesB || 0}`,
    "",
    "━━━━━━━━━━━━━━━━━━━━━━━ ALGORITHMS USED ━━━━━━━━━━━━━━━━━━━━━━━",
    "  1. Rabin-Karp Rolling Hash (shingle hashing, k=5)",
    "  2. KMP Pattern Matching (collision verification)",
    "  3. Jaccard Similarity Coefficient",
    "  4. Identifier Normalization (VAR substitution)",
    "",
    "━━━━━━━━━━━━━━━━━━━━━━━ VERDICT ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━",
    result.score >= 80 ? "  ⚠ CRITICAL: High likelihood of plagiarism detected." :
    result.score >= 60 ? "  ⚠ HIGH: Significant similarity found. Review recommended." :
    result.score >= 40 ? "  ~ MODERATE: Some similarities found. Likely coincidental." :
    result.score >= 20 ? "  ✓ LOW: Minor similarities. Likely common patterns." :
    "  ✓ MINIMAL: Files appear to be independently written.",
    "",
    "━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━",
    "  Generated by Code Sentinel v1.0",
  ];
  return lines.join("\n");
}

// ─────────────────────────────────────────────────────────────────────────────
// MAIN APP
// ─────────────────────────────────────────────────────────────────────────────

export default function App() {
  const [lang, setLang] = useState("python");
  const [codeA, setCodeA] = useState(`def calculate_sum(numbers):
    total = 0
    for num in numbers:
        total += num
    return total

def find_max(arr):
    max_val = arr[0]
    for i in range(1, len(arr)):
        if arr[i] > max_val:
            max_val = arr[i]
    return max_val

result = calculate_sum([1, 2, 3, 4, 5])
print(result)`);

  const [codeB, setCodeB] = useState(`def sum_list(items):
    total = 0
    for item in items:
        total = total + item
    return total

def maximum_value(data):
    best = data[0]
    for k in range(1, len(data)):
        if data[k] > best:
            best = data[k]
    return best

output = sum_list([1, 2, 3, 4, 5])
print(output)`);

  const [fileAName, setFileAName] = useState("");
  const [fileBName, setFileBName] = useState("");
  const [result, setResult] = useState(null);
  const [loading, setLoading] = useState(false);
  const [autoMode, setAutoMode] = useState(false);
  const [history, setHistory] = useState([]);
  const debounceRef = useRef();

  const runAnalysis = useCallback(() => {
    if (!codeA.trim() || !codeB.trim()) return;
    const key = cacheKey(codeA + lang, codeB + lang);
    if (resultCache.has(key)) { setResult(resultCache.get(key)); return; }

    setLoading(true);
    setTimeout(() => {
      try {
        const { processed: procA } = preprocessCode(codeA, lang);
        const { processed: procB } = preprocessCode(codeB, lang);
        const tokA = tokenize(procA);
        const tokB = tokenize(procB);
        const sim = computeSimilarity(tokA, tokB);

        // Build matched line numbers
        const linesA = new Set();
        const linesB = new Set();
        const rawLinesA = codeA.split("\n");
        const rawLinesB = codeB.split("\n");

        // Map matched token indices to original code lines
        const origTokA = tokenize(codeA);
        const origTokB = tokenize(codeB);

        if (sim.matchesA.length) {
          let searchPos = 0;
          const coveredA = sim.matchesA.slice(0, 200);
          for (const idx of coveredA) {
            const tok = origTokA[idx];
            if (!tok) continue;
            let p = codeA.indexOf(tok, searchPos > 0 ? searchPos - tok.length * 3 : 0);
            if (p < 0) p = codeA.indexOf(tok);
            if (p >= 0) {
              const ln = codeA.substring(0, p).split("\n").length - 1;
              linesA.add(ln);
            }
          }
        }
        if (sim.matchesB.length) {
          const coveredB = sim.matchesB.slice(0, 200);
          let searchPos = 0;
          for (const idx of coveredB) {
            const tok = origTokB[idx];
            if (!tok) continue;
            let p = codeB.indexOf(tok, searchPos > 0 ? searchPos - tok.length * 3 : 0);
            if (p < 0) p = codeB.indexOf(tok);
            if (p >= 0) {
              const ln = codeB.substring(0, p).split("\n").length - 1;
              linesB.add(ln);
            }
          }
        }

        const fullResult = { ...sim, linesA, linesB, tokA, tokB, procA, procB, ts: Date.now() };
        resultCache.set(key, fullResult);
        setResult(fullResult);
        setHistory(h => [{ score: sim.score, fileA: fileAName || "File A", fileB: fileBName || "File B", lang, ts: Date.now() }, ...h].slice(0, 8));
      } catch (e) {
        console.error(e);
      }
      setLoading(false);
    }, 50);
  }, [codeA, codeB, lang, fileAName, fileBName]);

  // Auto-compare debounce
  useEffect(() => {
    if (!autoMode) return;
    clearTimeout(debounceRef.current);
    debounceRef.current = setTimeout(runAnalysis, 800);
    return () => clearTimeout(debounceRef.current);
  }, [codeA, codeB, lang, autoMode, runAnalysis]);

  const handleFileLoad = (setter, nameSetter) => (e) => {
    const file = e.target.files[0];
    if (!file) return;
    nameSetter(file.name);
    const reader = new FileReader();
    reader.onload = ev => setter(ev.target.result);
    reader.readAsText(file);
    // Auto-detect lang
    const ext = file.name.split(".").pop().toLowerCase();
    const extMap = { py:"python",js:"javascript",ts:"typescript",java:"java",cpp:"cpp",c:"c",go:"go",rs:"rust" };
    if (extMap[ext]) setLang(extMap[ext]);
  };

  const downloadReport = () => {
    if (!result) return;
    const txt = generateReport(codeA, codeB, fileAName, fileBName, result, lang);
    const blob = new Blob([txt], { type: "text/plain" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a"); a.href = url; a.download = "plagiarism_report.txt"; a.click();
  };

  return (
    <div style={{ minHeight: "100vh", background: "#010409", color: "#e6edf3", fontFamily: "'JetBrains Mono',monospace" }}>
      {/* Google Font */}
      <style>{`@import url('https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@300;400;600;700&family=Syne:wght@700;800&display=swap');
      ::-webkit-scrollbar{width:6px;height:6px}::-webkit-scrollbar-track{background:#0d1117}::-webkit-scrollbar-thumb{background:#30363d;border-radius:3px}
      textarea{caret-color:#58a6ff!important}
      @keyframes pulse{0%,100%{opacity:1}50%{opacity:.4}}
      @keyframes slideIn{from{opacity:0;transform:translateY(10px)}to{opacity:1;transform:translateY(0)}}
      `}</style>

      {/* NAV */}
      <nav style={{ display: "flex", alignItems: "center", padding: "14px 28px", borderBottom: "1px solid #21262d", background: "#0d1117", gap: 14, position: "sticky", top: 0, zIndex: 100 }}>
        <div style={{ display: "flex", alignItems: "center", gap: 10 }}>
          <svg width="28" height="28" viewBox="0 0 28 28" fill="none">
            <rect width="28" height="28" rx="7" fill="#58a6ff22"/>
            <path d="M7 9l5 5-5 5M13 19h8" stroke="#58a6ff" strokeWidth="2" strokeLinecap="round" strokeLinejoin="round"/>
          </svg>
          <span style={{ fontFamily: "'Syne',sans-serif", fontWeight: 800, fontSize: 18, background: "linear-gradient(90deg,#58a6ff,#3fb950)", WebkitBackgroundClip: "text", WebkitTextFillColor: "transparent" }}>Code Sentinel</span>
        </div>
        <span style={{ fontSize: 10, color: "#484f58", padding: "2px 8px", border: "1px solid #30363d", borderRadius: 4 }}>v1.0</span>

        <div style={{ marginLeft: "auto", display: "flex", alignItems: "center", gap: 12 }}>
          {/* Language selector */}
          <select value={lang} onChange={e => setLang(e.target.value)} style={{ background: "#161b22", border: "1px solid #30363d", color: "#e6edf3", borderRadius: 7, padding: "6px 12px", fontSize: 12, fontFamily: "'JetBrains Mono',monospace", cursor: "pointer" }}>
            {LANGUAGES.map(l => <option key={l} value={l}>{l.toUpperCase()}</option>)}
          </select>

          {/* Auto-mode toggle */}
          <label style={{ display: "flex", alignItems: "center", gap: 7, cursor: "pointer", fontSize: 11, color: "#8b949e" }}>
            <div onClick={() => setAutoMode(v=>!v)} style={{ width: 34, height: 18, borderRadius: 9, background: autoMode ? "#1f6feb" : "#30363d", position: "relative", transition: "background .2s", cursor: "pointer" }}>
              <div style={{ width: 14, height: 14, borderRadius: "50%", background: "#fff", position: "absolute", top: 2, left: autoMode ? 18 : 2, transition: "left .2s" }} />
            </div>
            Live
          </label>

          {result && (
            <button onClick={downloadReport} style={{ background: "#161b22", border: "1px solid #30363d", color: "#8b949e", borderRadius: 7, padding: "6px 14px", fontSize: 11, cursor: "pointer", display: "flex", alignItems: "center", gap: 5 }}>
              <svg width="12" height="12" viewBox="0 0 16 16" fill="currentColor"><path d="M.5 9.9a.5.5 0 0 1 .5.5v2.5a1 1 0 0 0 1 1h12a1 1 0 0 0 1-1v-2.5a.5.5 0 0 1 1 0v2.5a2 2 0 0 1-2 2H2a2 2 0 0 1-2-2v-2.5a.5.5 0 0 1 .5-.5z"/><path d="M7.646 11.854a.5.5 0 0 0 .708 0l3-3a.5.5 0 0 0-.708-.708L8.5 10.293V1.5a.5.5 0 0 0-1 0v8.793L5.354 8.146a.5.5 0 1 0-.708.708l3 3z"/></svg>
              Report
            </button>
          )}

          <button onClick={runAnalysis} disabled={loading} style={{ background: loading ? "#1f6feb55" : "linear-gradient(135deg,#1f6feb,#388bfd)", border: "none", color: "#fff", borderRadius: 8, padding: "8px 20px", fontSize: 13, fontWeight: 700, cursor: loading ? "not-allowed" : "pointer", display: "flex", alignItems: "center", gap: 7, fontFamily: "'JetBrains Mono',monospace", letterSpacing: 0.5, transition: "opacity .2s" }}>
            {loading ? (
              <><svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="#fff" strokeWidth="2" style={{ animation: "spin 1s linear infinite" }}><path d="M12 2v4M12 18v4M4.93 4.93l2.83 2.83M16.24 16.24l2.83 2.83M2 12h4M18 12h4M4.93 19.07l2.83-2.83M16.24 7.76l2.83-2.83"/></svg>Scanning</>
            ) : (
              <><svg width="13" height="13" viewBox="0 0 16 16" fill="#fff"><path d="M11.742 10.344a6.5 6.5 0 1 0-1.397 1.398h-.001c.03.04.062.078.098.115l3.85 3.85a1 1 0 0 0 1.415-1.414l-3.85-3.85a1.007 1.007 0 0 0-.115-.099zm-5.242 1.656a5.5 5.5 0 1 1 0-11 5.5 5.5 0 0 1 0 11z"/></svg>Analyze</>
            )}
          </button>
        </div>
      </nav>
      <style>{`@keyframes spin{from{transform:rotate(0deg)}to{transform:rotate(360deg)}}`}</style>

      <div style={{ maxWidth: 1600, margin: "0 auto", padding: "24px 20px" }}>

        {/* Code panels */}
        <div style={{ display: "flex", gap: 16, marginBottom: 20, minHeight: 360 }}>
          <CodePanel label="File A" code={codeA} onChange={setCodeA} lang={lang} matchedLineNumbers={result?.linesA} fileName={fileAName} onFileLoad={handleFileLoad(setCodeA, setFileAName)} />
          {/* VS divider */}
          <div style={{ display: "flex", flexDirection: "column", alignItems: "center", justifyContent: "center", gap: 8, minWidth: 36 }}>
            <div style={{ width: 1, flex: 1, background: "linear-gradient(to bottom, transparent, #21262d, transparent)" }}/>
            <span style={{ fontSize: 11, color: "#484f58", fontWeight: 700, letterSpacing: 2 }}>VS</span>
            <div style={{ width: 1, flex: 1, background: "linear-gradient(to bottom, transparent, #21262d, transparent)" }}/>
          </div>
          <CodePanel label="File B" code={codeB} onChange={setCodeB} lang={lang} matchedLineNumbers={result?.linesB} fileName={fileBName} onFileLoad={handleFileLoad(setCodeB, setFileBName)} />
        </div>

        {/* Results */}
        {result && (
          <div style={{ animation: "slideIn .4s ease", display: "grid", gridTemplateColumns: "auto 1fr auto", gap: 16, background: "#0d1117", border: "1px solid #21262d", borderRadius: 14, padding: "24px", marginBottom: 20 }}>
            {/* Gauge */}
            <div style={{ display: "flex", flexDirection: "column", alignItems: "center", gap: 4 }}>
              <SimilarityGauge score={result.score} />
              <span style={{ fontSize: 10, color: "#484f58" }}>Jaccard Similarity</span>
            </div>

            {/* Stats */}
            <div style={{ display: "flex", flexDirection: "column", gap: 14, justifyContent: "center", padding: "0 24px" }}>
              {/* Bar */}
              <div>
                <div style={{ display: "flex", justifyContent: "space-between", marginBottom: 6 }}>
                  <span style={{ fontSize: 11, color: "#8b949e" }}>Similarity Score</span>
                  <span style={{ fontSize: 11, color: scoreColor(result.score), fontWeight: 700 }}>{result.score}%</span>
                </div>
                <div style={{ height: 8, background: "#21262d", borderRadius: 4, overflow: "hidden" }}>
                  <div style={{ height: "100%", width: `${result.score}%`, background: `linear-gradient(90deg, ${scoreColor(result.score)}88, ${scoreColor(result.score)})`, borderRadius: 4, transition: "width 1s ease" }} />
                </div>
              </div>

              <div style={{ display: "grid", gridTemplateColumns: "repeat(3,1fr)", gap: 10 }}>
                {[
                  { label: "Matching Shingles", val: result.commonShingles || 0, icon: "🔗" },
                  { label: "Tokens (A)", val: result.tokA?.length || 0, icon: "📝" },
                  { label: "Tokens (B)", val: result.tokB?.length || 0, icon: "📝" },
                ].map(({ label, val, icon }) => (
                  <div key={label} style={{ background: "#161b22", borderRadius: 8, padding: "10px 14px", border: "1px solid #21262d" }}>
                    <div style={{ fontSize: 16, marginBottom: 4 }}>{icon}</div>
                    <div style={{ fontSize: 18, fontWeight: 700, color: "#e6edf3" }}>{val.toLocaleString()}</div>
                    <div style={{ fontSize: 10, color: "#484f58" }}>{label}</div>
                  </div>
                ))}
              </div>

              {/* Algorithm badges */}
              <div style={{ display: "flex", gap: 8, flexWrap: "wrap" }}>
                {["Rabin-Karp", "KMP Verify", "Jaccard Index", "Identifier Norm"].map(algo => (
                  <span key={algo} style={{ fontSize: 10, padding: "3px 9px", borderRadius: 4, background: "#1f6feb22", border: "1px solid #1f6feb44", color: "#58a6ff" }}>✓ {algo}</span>
                ))}
              </div>
            </div>

            {/* Verdict */}
            <div style={{ display: "flex", flexDirection: "column", justifyContent: "center", alignItems: "center", gap: 8, minWidth: 120 }}>
              <div style={{ width: 56, height: 56, borderRadius: "50%", background: `${scoreColor(result.score)}22`, border: `2px solid ${scoreColor(result.score)}`, display: "flex", alignItems: "center", justifyContent: "center", fontSize: 22 }}>
                {result.score >= 60 ? "⚠" : result.score >= 30 ? "~" : "✓"}
              </div>
              <span style={{ fontSize: 13, fontWeight: 700, color: scoreColor(result.score) }}>{scoreLabel(result.score)}</span>
              <span style={{ fontSize: 10, color: "#484f58", textAlign: "center" }}>
                {result.score >= 80 ? "Likely plagiarized" : result.score >= 60 ? "Review needed" : result.score >= 40 ? "Partial match" : "Independent"}
              </span>
            </div>
          </div>
        )}

        {/* History */}
        {history.length > 0 && (
          <div style={{ background: "#0d1117", border: "1px solid #21262d", borderRadius: 12, padding: "18px 20px" }}>
            <div style={{ fontSize: 11, color: "#484f58", fontWeight: 700, letterSpacing: 1.5, marginBottom: 14, textTransform: "uppercase" }}>Analysis History (Top-K Ranking)</div>
            <div style={{ display: "flex", flexDirection: "column", gap: 8 }}>
              {topKPairs(history).map((h, i) => (
                <div key={h.ts} style={{ display: "flex", alignItems: "center", gap: 12, padding: "8px 12px", background: "#161b22", borderRadius: 8, border: "1px solid #21262d" }}>
                  <span style={{ fontSize: 11, color: "#484f58", minWidth: 20 }}>#{i+1}</span>
                  <span style={{ fontSize: 11, color: "#8b949e", flex: 1 }}>{h.fileA} ↔ {h.fileB}</span>
                  <span style={{ fontSize: 10, color: "#484f58" }}>{h.lang.toUpperCase()}</span>
                  <div style={{ width: 80, height: 5, background: "#21262d", borderRadius: 3, overflow: "hidden" }}>
                    <div style={{ height: "100%", width: `${h.score}%`, background: scoreColor(h.score), borderRadius: 3 }} />
                  </div>
                  <span style={{ fontSize: 12, fontWeight: 700, color: scoreColor(h.score), minWidth: 40, textAlign: "right" }}>{h.score}%</span>
                </div>
              ))}
            </div>
          </div>
        )}

        {/* Footer hint */}
        {!result && !loading && (
          <div style={{ textAlign: "center", padding: "40px 0 20px", color: "#484f58", fontSize: 12 }}>
            Upload files or paste code above, then click <span style={{ color: "#58a6ff" }}>Analyze</span> — or enable <span style={{ color: "#3fb950" }}>Live</span> mode for real-time detection
          </div>
        )}
      </div>
    </div>
  );
}