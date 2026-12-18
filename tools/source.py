def lean_code(src):
    """Remove nested comments, line comments and quoted strings for linting."""
    result, i, depth = [], 0, 0
    while i < len(src):
        if depth:
            if src.startswith('/-', i):
                depth += 1; i += 2
            elif src.startswith('-/', i):
                depth -= 1; i += 2
            else:
                result.append('\n' if src[i] == '\n' else ' '); i += 1
        elif src.startswith('/-', i):
            depth = 1; i += 2; result.append(' ')
        elif src.startswith('--', i):
            e = src.find('\n', i)
            if e < 0:
                break
            result.append('\n'); i = e + 1
        elif src[i] == '"':
            i += 1; result.append(' ')
            while i < len(src):
                if src[i] == '\\':
                    i += 2
                elif src[i] == '"':
                    i += 1; break
                else:
                    i += 1
        else:
            result.append(src[i]); i += 1
    if depth:
        raise ValueError('unclosed Lean comment')
    return ''.join(result)


